// Compare the directly interpreted control flow, kernel and direct guest
// against a separate imperative specification. No generated code is run
// as JavaScript. All source programs are enumerated by the rules below.
import {readFileSync,writeFileSync,mkdtempSync,unlinkSync,rmdirSync} from "node:fs";
import {resolve,join} from "node:path";
import {tmpdir} from "node:os";
import {createHash} from "node:crypto";
import {execFileSync} from "node:child_process";
import assert from "node:assert/strict";
import {loadEngine} from "../site/engine.js";
import compiled from "../site/run.js";
const kit=process.argv.includes("--kit"), read=file=>readFileSync(file,"utf8");
const config=kit? JSON.parse(read("workbench/engine.js").split(";\n",1)[0].slice("window.clockwingOffline=".length))
   : {wasm:readFileSync("site/compiler.wasm").toString("base64"),examples:[]};
const engine=await loadEngine(config);
const cli=resolve(kit?".":"target/release",process.platform==="win32"?"clockwing.exe":"clockwing");
const host=read("profiles/local.host");
const actions=["continue","break","return","fail"];
// Run once for every permutation of the first three control transfers,
// then replace each kind in turn by an assertion failure.
function* choices(prefix,rest){
  if(prefix.length===3) yield prefix;
  else for(const a of rest)yield* choices([...prefix,a],rest.filter(x=>x!==a));
}
function source(config){
  const {order,outer,inner,alternate,cases}=config;
  function loop(n,kind) {
    return kind==="for" ? "for "+n+" in 0..2 {" :
      "var c"+n+" = 0;\n    while c"+n+" < 2 limit 2 {\n      let "+n+" = c"+n+";\n      c"+n+" += 1;";
  }
  function statement(i) {
    return {continue:"continue;",break:"break;",return:"return total;",fail:"assert false;"}[order[i]];
  }
  // Match labels need not be written in tag order. Each arm carries
  // precisely the work that precedes the same transfer in the if chain.
  const bodies=[statement(0),"total += "+(3+Number(alternate))+"; "+statement(1),
    "total += "+(8+Number(alternate))+"; "+statement(2),"total += "+(19+Number(alternate))+";"];
  const labels=alternate?[1,0,3,2]:[3,2,1,0];
  return [
    ...(cases?["enum V { A, B, C, D }"]:[]),
    "type Symbol = int[0..=3];",
    "fn visit(xs: ["+(cases?"V":"Symbol")+"; 4], seed: Symbol) -> i32 {",
    "  state last: Symbol = 0;",
    "  var total = last;",
    "  last = seed;",
    "  "+loop("i",outer),
    "    total += 7;",
    "    "+loop("j",inner),
    "      let x = xs[2 * i + j];",
    ...(cases?[
      "      match x {",
      ...labels.map(i=>"        V."+"ABCD"[i]+" => { "+bodies[i]+" },"),
      "      }",
    ]:[
    "      if x == 0 { "+statement(0)+" }"+(alternate?" else { total += 1; }":""),
    "      total += 3;",
    "      if x == 1 { "+statement(1)+" }",
    "      total += 5;",
    "      if x == 2 { "+statement(2)+" }",
    "      total += 11;",
    ]),
    "    }",
    "    total += 50;",
    "  }",
    "  return total + 1000;",
    "}",
    "entry visit deadline 2ms fallback -1;",
    "",
  ].join("\n");
}

// The independent algorithm visits the original 2x2 matrix in row order.
// Transfer decisions are interpreted here, without the compiler's flags,
// expression lowering, loop expansion, or source interpreter.
function expected(xs,previous,config,seed) {
  let total=previous;
  const transfers=[];
  const done=(value,status=0)=>({value,status,state:status?0:seed,transfers});
  for (const row of [xs.slice(0,2),xs.slice(2)]) {
    total+=7;
    for(const x of row){
      if (x!==0)total+=3+Number(config.alternate);
      if (x>=2)total+=5;
      if (x===3) {total+=11;continue;}
      const action=config.order[x];
      transfers.push(action);
      if(action==="return")return done(total);
      if(action==="fail")return done(-1,5);
      if(action==="break")break;
      assert.equal(action,"continue");
    }
    total+=50;
  }
  transfers.push("return");
  return done(total+1000);
}

// Before each examined invocation place the desired symbol into the
// retained state with a normal call. Check the priming calls too, so the
// next call detects any failure to reset after an aborted visit.
function inputs(config,n) {
  const calls=[], results=[];
  let previous=0;
  function one(xs,k) {
    const args=config.cases?xs.map(x=>"V."+"ABCD"[x]):xs;
    calls.push("visit(["+args.join(",")+"],"+k+")");
    const result=expected(xs,previous,config,k);
    previous=result.state;
    results.push(result);
  }
  for (let word=0;word<256;++word) {
    one([3,3,3,3],n);
    const xs=Array.from({length:4},(_,j)=>(word>>(j*2))&3);
    one(xs,(word+n+1)%4);
  }
  return {calls,results};
}
const dir=mkdtempSync(join(tmpdir(),"clockwing-control-")), file=join(dir,"visit.cw");
const digest=createHash("sha256"), traces=createHash("sha256"), outputs=createHash("sha256");
const replies=[createHash("sha256"),createHash("sha256")];
function compare(config,program,n){
  const {calls,results}=inputs(config,n);
  const text=calls.join("\n");
  const walk=compiled.checked(engine.evaluate(45,program,text));
  const native=execFileSync(cli,["trace",file,"--frames",...calls],{maxBuffer:2**21}).toString().replace(/\r\n/g,"\n").trimEnd();
  assert(native===walk,"native trace differs from browser");
  traces.update(walk);
  let i=0,transfers=[],committed=false,failures=0;
  for (const step of walk.split("\n")){
    const [,,k,v]=step.split("\t"),expected=results[i];
    if(k==="assert" && v==="false") transfers.push("fail");
    if(["continue","break","return"].includes(k))transfers.push(k);
    if(k==="stage"){
      assert.equal(v,"last = "+expected.state);
      committed=true;
    }
    if(k==="commit" || k==="reset"){
      assert.deepEqual(transfers,expected.transfers);
      assert.equal(committed,expected.status===0);
      if (expected.status) {
        assert.equal(k,"reset");
        assert.equal(v,"visit · Assertion");
        failures++;
      } else {
        assert.equal(k,"commit");
        assert.equal(v,"visit = "+expected.value);
      }
      i++;
      transfers=[];
      committed=false;
    }
  }
  assert.equal(i,results.length);
  const frames=compiled.play(engine,program,host,text).frames.split("\n");
  assert.equal(frames.length,results.length);
  frames.forEach((frame,j)=>{
    const fields=frame.split("\t");
    const expected=Buffer.alloc(128);
    expected.writeInt32LE(results[j].value);
    assert.equal(+fields[6],results[j].status);
    assert.equal(fields[8],expected.toString("hex"));
    outputs.update(fields[6]).update(expected);
    replies[Number(config.cases)].update(fields[6]).update(expected);
  });
  return failures;
}
const study={programs:0, contexts:0, calls:0, faults:0, groups:[]};
try {
  for (const cases of [false,true])for(const outer of ["for","while"])for(const inner of ["for","while"]){
    const group={syntax:cases?"match":"if",outer,inner,programs:0,min:Infinity,max:0,faults:0};
    for (const order of choices([],actions))for(const alternate of [false,true]){
      const config={order,outer,inner,alternate,cases}, program=source(config);
      writeFileSync(file,program);
      digest.update(program);
      try {
        const operations=Number(compiled.checked(engine.evaluate(32,program)).match(/operations (\d+)/)[1]);
        group.programs++;
        group.min=Math.min(group.min,operations);
        group.max=Math.max(group.max,operations);
        for(let n=0;n<4;++n)group.faults+=compare(config,program,n);
      } catch(e) {console.error(program);throw e;}
    }
    study.groups.push(group);
    study.programs+=group.programs;
    study.faults+=group.faults;
    console.log(group);
  }
  study.contexts=study.programs*4*256;
  study.calls=study.contexts*2;
  const [branches,matches]=replies.map(x=>x.digest("hex"));
  assert.equal(branches,matches,"if and match responses disagree");
  study.paired_response_sha256=branches;
  study.source_sha256=digest.digest("hex");
  study.trace_sha256=traces.digest("hex");
  study.response_sha256=outputs.digest("hex");
  const record="research/results/control.json";
  if(process.argv.includes("--check"))assert.deepEqual(study,JSON.parse(read(record)));
  else writeFileSync(record,JSON.stringify(study,null,2)+"\n");
  console.log(study.programs,"programs,",study.contexts,"contexts and",study.calls,"source and binary calls agree.");
} finally {
  unlinkSync(file);
  rmdirSync(dir);
}
