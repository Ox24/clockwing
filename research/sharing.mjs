import {readFileSync,writeFileSync,mkdtempSync,unlinkSync,rmdirSync,existsSync} from "node:fs";
import {resolve,join} from "node:path";
import {tmpdir} from "node:os";
import {createHash} from "node:crypto";
import {execFileSync,spawnSync} from "node:child_process";
import assert from "node:assert/strict";
import {loadEngine} from "../site/engine.js";
import compiled from "../site/run.js";
const kit=process.argv.includes("--kit"), read=file=>readFileSync(file,"utf8");
const config=kit? JSON.parse(read("workbench/engine.js").split(";\n",1)[0].slice("window.clockwingOffline=".length))
   : {wasm:readFileSync("site/compiler.wasm").toString("base64"),examples:[]};
const engine=await loadEngine(config);
const cli=resolve(kit?".":"target/release",process.platform==="win32"?"clockwing.exe":"clockwing");
const host=read("profiles/local.host");

// Every signed input pair and both guard values. A helper assertion
// exposes the wrong guard and a later assertion tests shifted failures.
const ops = [
  ["gain","2 * x + y",(x,y)=>2*x+y],
  ["product","x * y",(x,y)=>x*y],
  ["energy","x * x + y * y",(x,y)=>x*x+y*y],
  ["distance","max(x, y) - min(x, y)",(x,y)=>Math.abs(x-y)],
  ["nearest","if abs(x) < abs(y) { x } else { y }",(x,y)=>Math.abs(x)<Math.abs(y)?x:y],
  ["mean","(x + y) / 2",(x,y)=>Math.trunc((x+y)/2)],
  ["clip","max(-2, min(2, x - y))",(x,y)=>Math.max(-2,Math.min(2,x-y))],
  ["mix","x * x - 2 * x * y + y * y",(x,y)=>(x-y)**2],
];
const layouts = {
  repeated:   "[work(x,y), work(x,y)]",
  exchanged:  "[work(x,y), work(y,x)]",
  literal:    "[work(x,1), work(x,1)]",
  changed:    "[work(x,1), work(x,2)]",
  nested:     "if t { if x >= 0 { [work(x,y), work(x,y)] } else { [y,x] } } else { [x,y] }",
  separated:  "[if t { work(x,y) } else { 0 }, if t { 0 } else { work(x,y) }]",
  paths:      "[left(x,y), right(x,y)]",
  aliases:    "[left(x,y), right(x,y)]",
  different:  "[left(x,y), right(x,y)]",
  sizes:      "[work[1](x,y), work[2](x,y)]",
  instances:  "[a,b]",
};
function program(key,expr){
  const fn="shared fn work(x:i8, y:i8) -> i32 { let v = "+expr+"; assert x != 2 || y != 2; return v; }";
  const path=name=>"fn "+name+"(x:i8,y:i8)->i32 { return work(x,y); }";
  const prefix={
    paths:[fn,path("left"),path("right")].join("\n"),
    different:fn.replace("work","left")+"\n"+fn.replace("work","right"),
    aliases:"module Calc { export "+fn+" }\nimport Calc.work as left;\nimport Calc.work as right;",
    sizes:fn.replace("work","work[N in 1..=2]"),
    instances:fn+"\nfn remember(x:i8,y:i8)->i32 { state value:i32=0; let was=value; value=work(x,y); return was; }"
  }[key]??fn;
  const state=key==="instances"?"    let a=step remember(x,y);\n    let b=step remember(x,y);\n":"";
  return prefix+"\nfn run(x:int[-2..=2],y:int[-2..=2],t:bool) -> [i32;2] {\n"+state+
    "    let out = "+layouts[key]+";\n    assert x != -2 || y != -2;\n    return out;\n}\n"+
    "entry run every 2ms deadline 1000us fallback [0;2];\n";
}
function pack(values) {
  const b=Buffer.alloc(128);
  let at=0;
  for (const word of values.flat()) {
    if(typeof word==="boolean")b.writeUInt8(+word,at++);
    else {b.writeInt32LE(word,at); at+=4}
  }
  return b.toString("hex");
}
function oracle(key,f) {
  const values=[], timed=[];
  let last=0;
  for(let mode=0;mode<4;mode++){
    for(let b=0;b<=1;b++)for(let x=-2;x<=2;x++)for(let y=-2;y<=2;y++){
      const n=timed.length, t=!!b, call="run("+[x,y,t].join(", ")+")";
      const p=f(x,y), q=f(y,x);
      const active=key!=="nested" || (t && x>=0);
      const fails=x===2 && ({
        literal:false, changed:true, nested:active && y===2
      }[key]??(y===2)) || (x===-2 && y===-2);
      const out={
        literal:[f(x,1),f(x,1)],changed:[f(x,1),f(x,2)],
        exchanged:[p,q],nested:active?[p,p]:t?[y,x]:[x,y],
        separated:t?[p,0]:[0,p],instances:[last,last]
      }[key]??[p,p];
      // Mode 0 at the deadline, 1 strictly earlier, 2 just late, 3 invalid.
      // An assertion at begin takes precedence over a later handoff fault.
      const gate=[990,989,991,990][mode], valid=+(mode!==3);
      const status=!valid?1:fails?5:mode===2?7:0;
      const prefix=[n,n,valid,0,10,gate].join(" ")+" | ";
      timed.push({prefix,call,status,input:pack([x,y,t]),output:pack(status?[0,0]:out)});
      if(mode===0)values.push({call,fails,p,out});
      last=status?0:p;
    }
  }
  // Functional eval gets valid calls in order with no fault injections.
  last=0;
  const plain=[];
  for(const item of values)if(!item.fails) {
    const out=key==="instances"?[last,last]:item.out;
    plain.push({call:item.call,answer:"["+out.join(", ")+"]"});
    last=item.p;
  }
  return {plain,timed,failed:values.filter(v=>v.fails).map(v=>v.call)};
}
const report={pairs:0,programs:0,smaller:0,unchanged_guests:0,
  max_saved:0,ordinary_sum:0,retained_sum:0,admitted_at_80us:[0,0],newly_admitted:0,
  functional:0,rejected:0,timed:0,normal:0,invalid:0,assertion:0,late:0,
  lean_slots:0,shifted_first_failures:0,byte_comparisons:0,rows:[]};
const sources=createHash("sha256"), observations=createHash("sha256");
const dir=mkdtempSync(join(tmpdir(),"clockwing-sharing-"));
const file=join(dir,"trial.cw"), trace=join(dir,"trial.cwr"), batch=join(dir,"cases.jsonl");
const cases=[], guests=[];
const raw=(...args)=>execFileSync(cli,args,{maxBuffer:2**21,windowsHide:true,timeout:60000});
const text=(...args)=>raw(...args).toString().replace(/\r\n/g,"\n").trimEnd();
const digest=data=>createHash("sha256").update(data).digest("hex");
// Separate implementation-limit tests. These are outside the paired study.
function limits(){
  function make(m,n){
    return "shared fn term(x:i8) -> i16 {return sum j in 0.."+m+" { x };}\n"+
           "fn run(x:i8) -> i32 {\n"+
           "  let a = sum k in 0.."+n+" { term(x) };\n"+
           "  let b = sum k in 0..75 { x };\n"+
           "  let c = sum k in 0..75 { x };\n"+
           "  return a+b+c;\n}\nentry run deadline 542us fallback 0;\n";
  }
  // m*n+151 requested, m+n+150 retained. Exercise the exact corner and
  // cross each limit by one while the other still has spare capacity.
  const source=make(9,97), logical=make(19,46), physical=make(8,99);
  writeFileSync(file,source);
  const table=compiled.checked(engine.evaluate(60,source)).trimEnd();
  assert.equal(table,text("ir",file,"--slots"));
  const slots=table.split("\n").slice(1).map(l=>+l.split("\t")[1]);
  assert.deepEqual([slots.length, new Set(slots).size,slots.at(-1)],[1024,256,255]);
  const inputs=Array.from({length:256},(_,i)=>i-128);
  const lines=inputs.map((x,i)=>[i,i,1,0,10,532].join(" ")+" | run("+x+")").join("\n");
  writeFileSync(trace,lines);
  const {bytes,frames}=compiled.play(engine,source,host,lines);
  assert.deepEqual(Buffer.from(bytes),raw("wasm",file,"profiles/local.host"));
  assert.equal(frames,text("simulate",file,"profiles/local.host",trace,"--frames"));
  const results=frames.split("\n");
  assert.equal(results.length,inputs.length);
  for(const [i,l] of results.entries()){
    const row=l.split("\t");
    assert.equal(+row[6],0);
    assert.equal(row[8],pack([inputs[i]*1023]));
  }
  for(const [src,reason] of [[logical,"1,024 operations"],[physical,"256 instructions"]]){
    writeFileSync(file,src);
    const got=engine.evaluate(60,src);
    assert.ok(!got.ok && got.text.includes(reason),got.text.slice(0,200));
    const native=spawnSync(cli,["ir",file,"--slots"],{encoding:"utf8",timeout:60000,windowsHide:true});
    assert.equal(native.status,1);
    assert.ok(native.stderr.includes(reason),native.stderr);
  }
  for(const [name,data] of [["limits.json",JSON.stringify([source,logical,physical])],["exact.wasm",bytes]]){
    const path=join(dir,name);
    writeFileSync(path,data,{flag:"wx"});
    guests.push(path);
  }
}
function check(source,oracle,variant){
  sources.update(source);
  writeFileSync(file,source);
  const rows=compiled.checked(engine.evaluate(47,source));
  assert.equal(rows,text("inspect",file,"--rows"));
  const [,,,cost,cells,inputs,outputs]=rows.split("\n").at(-1).split("\t").map(Number);
  assert.deepEqual([inputs,outputs],[9,8]);
  const timing=engine.evaluate(0,source,host);
  compiled.checked(timing);
  const us=timing.metrics[7];
  assert.equal(us,30+2*cost);
  const admit=d=>engine.evaluate(0,source.replace("1000us",d+"us"),host);
  assert.ok(admit(us).ok);
  const short=admit(us-1);
  assert(!short.ok && /deadline/.test(short.text));
  assert.equal(admit(80).ok,us<=80);
  report.admitted_at_80us[variant]+=+(us<=80);
  const calls=oracle.plain.map(t=>t.call), wanted=oracle.plain.map(t=>t.answer).join("\n");
  assert.equal(text("eval",file,...calls),wanted);
  assert.equal(compiled.checked(engine.evaluate(31,source,calls.join("\n"))),wanted);
  report.functional+=calls.length;
  for(const call of oracle.failed){
    const native=spawnSync(cli,["eval",file,call],{encoding:"utf8",timeout:60000,windowsHide:true});
    assert.equal(native.status,1,native.error?.message||native.stderr);
    const got=engine.evaluate(31,source,call);
    assert(!got.ok && /failed: Assertion/.test(got.text),got.text);
    assert.equal(native.stderr.trim(),got.text.trim());
    report.rejected++;
  }
  const lines=oracle.timed.map(t=>t.prefix+t.call).join("\n");
  writeFileSync(trace,lines);
  const {bytes,frames}=compiled.play(engine,source,host,lines);
  assert.deepEqual(Buffer.from(bytes),raw("wasm",file,"profiles/local.host"));
  assert.equal(frames,text("simulate",file,"profiles/local.host",trace,"--frames"));
  const replies=frames.split("\n");
  assert.equal(replies.length,oracle.timed.length);
  for(const [i,t] of oracle.timed.entries()){
    const row=replies[i].split("\t");
    assert.equal(+row[6],t.status,"wrong status in frame "+i);
    assert.equal(row[7],t.input,"wrong input in frame "+i);
    assert.equal(row[8],t.output,"wrong output in frame "+i);
    report.timed++;
    report[({0:"normal",1:"invalid",5:"assertion",7:"late"})[t.status]]++;
  }
  observations.update(wanted+"\n"+frames+"\n");
  const path=join(dir,report.pairs+(variant?"-new":"-old")+".wasm");
  writeFileSync(path,bytes,{flag:"wx"});
  guests.push(path);
  report.programs++;
  return {bytes,frames,cost,us,cells};
}

try{
  limits();
  for(const [kind,expr,calculate] of ops){
    for(const key of Object.keys(layouts)){
      const opt=program(key,expr), src=opt.replaceAll("shared fn","fn");
      const wanted=oracle(key,calculate);
      const old=check(src,wanted,0), now=check(opt,wanted,1);
      const saved=old.cost-now.cost;
      assert.equal(now.frames,old.frames);
      assert.equal(now.cells,old.cells);
      assert.equal(now.cells,key==="instances"?2:0);
      assert.ok(saved>=0);
      const same=Buffer.from(old.bytes).equals(Buffer.from(now.bytes));
      assert.equal(same,saved===0);
      report.smaller+=+(saved>0);
      report.unchanged_guests+=+same;
      report.ordinary_sum+=old.cost;
      report.retained_sum+=now.cost;
      report.max_saved=Math.max(report.max_saved,saved);
      if(old.us>80 && now.us<=80)report.newly_admitted++;
      report.rows.push({kind,key,old:old.cost,retained:now.cost,cells:old.cells,
        faults:wanted.failed.length,old_bytes:old.bytes.length,new_bytes:now.bytes.length,
        old_sha256:digest(old.bytes),new_sha256:digest(now.bytes)});
      cases.push(JSON.stringify([src,opt]));
      report.pairs++;
    }
    console.log(kind,"agrees across all layouts");
  }
  writeFileSync(batch,cases.join("\n")+"\n",{flag:"wx"});
  execFileSync("lake",["build","Clockwing.GuestSharing"],{timeout:900000,
    stdio:["ignore","pipe","inherit"],maxBuffer:8<<20});
  const lean=execFileSync("lake",["env","lean","--tstack=65536","-j1","--run","tools/ReadSharing.lean",dir],
    {encoding:"utf8",timeout:1200000}).trim().split(/\r?\n/);
  assert.equal(lean.length,report.pairs);
  for(const [i,label] of lean.entries()){
    const [before,after,failed,moved]=label.split(" ").map(Number), row=report.rows[i];
    assert.deepEqual([before,after,failed],[row.old,row.retained,row.faults]);
    assert.ok(0<=moved && moved<=failed);
    row.shifted=moved;
    report.lean_slots+=50;
    report.shifted_first_failures+=moved;
    report.byte_comparisons+=2;
  }
}finally{
  for(const path of [file,trace,batch,...guests]) if(existsSync(path))unlinkSync(path);
  rmdirSync(dir);
}
report.sources_sha256=sources.digest("hex");
report.observations_sha256=observations.digest("hex");
const output="research/results/sharing.json";
if(process.argv.includes("--check"))assert.deepEqual(report,JSON.parse(read(output)));
else writeFileSync(output,JSON.stringify(report,null,2)+"\n");
const {rows,...totals}=report;
console.log(totals);
