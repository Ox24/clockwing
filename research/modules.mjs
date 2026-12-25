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


// Each component has a private truth table over its own previous and
// current bit. Both components use identical local and exported names.
// Their complete input histories of length three fit in a small test.
function component(name, alias, table, modules) {
  const local=modules?"lookup":alias+"_lookup", visible=modules?"update":alias;
  const bit=i=>String(Boolean(table & (1<<i)));
  return (modules?"module "+name+" {\n":"")+
    "fn "+local+"(p:bool,x:bool)->bool {\n"+
    "  return if p {if x {"+bit(3)+"} else {"+bit(2)+"}} else {if x {"+bit(1)+"} else {"+bit(0)+"}};\n}\n"+
    (modules?"export ":"")+"fn "+visible+"(x:bool)->bool {\n"+
    "  state previous:bool=false;\n  let y="+local+"(previous,x);\n  previous=x;\n  return y;\n}\n"+
    (modules?"}\n":"");
}
function source(a,b,modules,swap=false) {
  const names=swap?["Right","Left"]:["Left","Right"];
  return component("Left","first",a,modules)+component("Right","second",b,modules)+
    (modules?"import "+names[0]+".update as first;\nimport "+names[1]+".update as second;\n":"")+
    "fn run(x:bool,y:bool)->[bool;2] {\n  let u=step first(x);\n  let v=step second(y);\n  return [u,v];\n}\n"+
    "entry run every 2ms deadline 1000us fallback [false;2];\n";
}
const pack=(x,y)=>(x?"01":"00")+(y?"01":"00")+"00".repeat(126);
function histories(a,b,timed) {
  let prev=0;
  const rows=[];
  for(let n=0;n<64;n++) {
    // All four choices at each of three successive instants. Timed runs
    // finish each history with a fault that must restore both histories.
    for(let i=0;i<(timed?4:3);i++) {
      const now=i<3?(n>>(2*i))&3:3, seq=rows.length;
      const fault=i===3?(n%2===0?1:7):0;
      const prefix=fault===1?seq+" "+seq+" 0 0 10 10 | ":
        fault===7?seq+" "+seq+" 1 0 10 991 | ":
        i===2?seq+" "+seq+" 1 0 10 990 | ":"";
      const x=!!(now&1),y=!!(now&2);
      const left=!fault && !!(a & (1<<((prev&1)*2+Number(x))));
      const right=!fault && !!(b & (1<<((prev&2)+Number(y))));
      rows.push({call:"run("+x+","+y+")",prefix,fault,
        answer:"["+left+", "+right+"]",input:pack(x,y),output:pack(left,right)});
      prev=fault?0:now;
    }
  }
  return rows;
}

const report={pairs:0,programs:0,identical_guests:0,swaps_detected:0,swaps_equivalent:0,
  ordinary_calls:0,timed_calls:0,invalid_inputs:0,late_outputs:0,at_deadline:0,rows:[]};
const sources=createHash("sha256"), observations=createHash("sha256");
const dir=mkdtempSync(join(tmpdir(),"clockwing-modules-")),files=new Set();
function write(name,data) {
  const path=join(dir,name);
  files.add(path);
  writeFileSync(path,data);
  return path;
}
const raw=(...args)=>execFileSync(cli,args,{maxBuffer:2**21,windowsHide:true,timeout:60000});
const text=(...args)=>raw(...args).toString().replace(/\r\n/g,"\n").trimEnd();
const digest=data=>createHash("sha256").update(data).digest("hex");
function exercise(id,mode,src,plain,timed) {
  sources.update(src);
  const file=write(id+"-"+mode+".cw",src);
  const calls=plain.map(t=>t.call), wanted=plain.map(t=>t.answer).join("\n");
  assert.equal(text("eval",file,...calls),wanted);
  assert.equal(compiled.checked(engine.evaluate(31,src,calls.join("\n"))),wanted);
  const lines=timed.map(t=>t.prefix+t.call).join("\n"), trace=write("calls.cwr",lines);
  const {bytes,frames}=compiled.play(engine,src,host,lines);
  assert.deepEqual(Buffer.from(bytes),raw("wasm",file,"profiles/local.host"));
  assert.equal(frames,text("simulate",file,"profiles/local.host",trace,"--frames"));
  const replies=frames.split("\n");
  assert.equal(replies.length,timed.length);
  for(const [i,t] of timed.entries()){
    const row=replies[i].split("\t");
    assert.equal(+row[6],t.fault,id+" status "+i);
    assert.equal(row[7],t.input,id+" input "+i);
    assert.equal(row[8],t.output,id+" output "+i);
    if(t.fault===1) report.invalid_inputs++;
    if(t.fault===7) report.late_outputs++;
    if(i%4===2) report.at_deadline++;
  }
  observations.update(wanted+"\n"+frames+"\n");
  report.ordinary_calls+=plain.length;
  report.timed_calls+=timed.length;
  report.programs++;
  return {bytes:Buffer.from(bytes),frames};
}

try{
  const limit=process.argv.includes("--smoke")?2:16;
  for(let a=0;a<limit;a++)for(let b=0;b<limit;b++){
    const id=report.pairs++;
    const plain=histories(a,b,false), timed=histories(a,b,true);
    const flat=exercise(id,"flat",source(a,b,false),plain,timed);
    const named=exercise(id,"modules",source(a,b,true),plain,timed);
    assert.equal(flat.frames,named.frames);
    assert.deepEqual(flat.bytes,named.bytes);
    report.identical_guests++;
    write(id+".wasm",flat.bytes);
    const wrong=source(a,b,true,true);
    sources.update(wrong);
    const replies=compiled.checked(engine.evaluate(31,wrong,plain.map(t=>t.call).join("\n")));
    assert.equal(replies,histories(b,a,false).map(t=>t.answer).join("\n"));
    const mismatch=replies.split("\n").findIndex((r,i)=>r!==plain[i].answer);
    assert.equal(mismatch<0,a===b);
    if(mismatch<0) report.swaps_equivalent++; else report.swaps_detected++;
    report.rows.push({a,b,guest:digest(named.bytes),first_swapped_difference:mismatch<0?null:mismatch+1});
  }
  execFileSync("lake",["build","Clockwing.Origin"],{windowsHide:true,timeout:900000,maxBuffer:2**24});
  const result=execFileSync("lake",["env","lean","--tstack=65536","-j1","--run",
    "tools/ReadModules.lean",dir,String(report.pairs)],{encoding:"utf8",windowsHide:true,timeout:300000});
  assert.equal(result.trim(),report.programs+" independent encodings agreed.");
  report.sources_sha256=sources.digest("hex");
  report.observations_sha256=observations.digest("hex");
  const path="research/results/modules.json";
  if(process.argv.includes("--check"))assert.deepEqual(report,JSON.parse(read(path)));
  else if(limit===16)writeFileSync(path,JSON.stringify(report,null,2)+"\n");
  const {rows,...totals}=report;
  console.log(totals);
}finally{
  for(const file of files)unlinkSync(file);
  rmdirSync(dir);
}
