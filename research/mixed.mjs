// Independent calendar and FIFO simulator. Timestamps are BigInts.
// Every number used to compute service comes from the fixed reviewer's
// opcode evidence and the target. No sampled time enters admission.
import assert from "node:assert/strict";
import {createHash} from "node:crypto";
import {readFileSync,writeFileSync,mkdtempSync,unlinkSync,rmdirSync} from "node:fs";
import {tmpdir} from "node:os";
import {join,resolve} from "node:path";
import {createRequire} from "node:module";
import {execFileSync} from "node:child_process";
const {loadEngine}=createRequire(import.meta.url)("../site/engine.js");
const kit=process.argv.includes("--kit"), read=name=>readFileSync(name,"utf8");
const config=kit ? JSON.parse(read("workbench/engine.js").split(";\n",1)[0].slice("window.clockwingOffline=".length))
                 : {wasm:readFileSync("site/compiler.wasm").toString("base64"),examples:[]};
const {mixed,witness,events,project}=await loadEngine(config);
const cli=resolve(kit ? "." : "target/release",process.platform==="win32"?"clockwing.exe":"clockwing");
const sha=data=>createHash("sha256").update(data).digest("hex");
const native=(...args)=>execFileSync(cli,["mixed",...args],{encoding:"utf8",maxBuffer:8*1024*1024}).replaceAll("\r\n","\n");
function readCase(name,negative){
  const review=JSON.parse(read("research/results/"+(negative?"miss":"mixed")+"-review.json"));
  const manifest="events/"+name+".cws",src=read(manifest);
  const dir=(kit?"events/generated/":"dist/events/")+name+"/";
  const files={},trace=read(negative?"events/tie.txt":"events/mixed.txt");
  assert.equal(sha(src),review.manifest_sha256);
  if(negative)assert.equal(sha(trace),review.trace_sha256);
  assert.equal(review.theorem,negative?"ReviewMixed.refuted":"ReviewMixed.deadlines");
  for(const [i,t] of review.tasks.entries()){
    for(const k of ["profile","source"]){
      files[t[k]]=read("events/"+t[k]);
      assert.equal(sha(files[t[k]]),t.sha256[k]);
    }
    assert.equal(sha(readFileSync(dir+"task-"+i+".wasm")),t.sha256.binary);
  }
  const output=negative?witness(src,files,trace):mixed(src,files);
  assert(output.ok,output.text.slice(0,200));
  const [report,...lines]=output.text.split("\0");
  assert.equal(report,read(dir+(negative?"miss.txt":"schedule.txt")));
  assert.equal(lines.length,review.tasks.length);
  for(const [i,line] of lines.entries())assert.equal(sha(Buffer.from(line.split("\t").at(-1),"hex")),review.tasks[i].sha256.binary);
  const proof=negative?witness(src,files,trace,true):mixed(src,files,true);
  assert(proof.ok,proof.text.slice(0,160));
  assert.equal(sha(proof.text),sha(read(dir+(negative?"Miss.lean":"System.lean"))));
  assert.equal(native(manifest,...(negative?["--witness","events/tie.txt"]:[])).trimEnd(),report.trimEnd());
  assert(!events(src,files).ok && !project(src,files).ok);
  return {files,src,review,trace,report,dir};
}
const good=readCase("mixed",false),bad=readCase("overload",true);
assert.equal(mixed(good.src,good.files,good.trace).text,read(good.dir+"timeline.txt"));
assert(!mixed(bad.src,bad.files).ok);
assert(!witness(bad.src,bad.files,"0 0\n0 1").ok);
assert(!witness(bad.src,bad.files,bad.trace+"\n1000000 1").ok);
assert(!witness(bad.src.replace("100001","100000"),bad.files,bad.trace).ok);
assert(!witness(good.src,good.files,good.trace).ok);
assert(bad.report.includes("200002 ns") && bad.report.includes("at least 2 ns"));
// Count supplied ticks, starting at an outage. One lost microsecond in
// each five-microsecond window. This gives a worst-case wall time.
function elapsed(demand) {
  let t=0;
  while(demand>0){if(t%5000>=1000)demand--;t++}
  return t;
}
const service=good.review.tasks.map(t=>elapsed(6000+1500+4*(18*128+t.opcodes.joint)));
assert.deepEqual(service,[24672,23744,23012]);
const jitter=[35000,35000,70000],deadlines=[200000,200000,210000],gaps=[1000000,1000000,750000];
const serviceSetup=service.map(x=>x+3000);
function periodic(phase,count,period=1000000n){
  const result=[];
  for(let n=0n;n<BigInt(count);n++)result.push([n*period,0],[n*period+BigInt(phase),1]);
  return result;
}
// Compute phase-dependent interference from an explicit timeline spanning
// the previous, current and next periods, with no modular arithmetic.
function costs(phase) {
  const jobs=periodic(phase,3);
  return service.map((c,i)=>{
    const t=i===2?null:jobs[2+i][0];
    const charges=service.map((v,k)=>{
      if(i===k||i===2||k===2)return serviceSetup[k];
      const previous=jobs.filter(([s,j])=>j===k && s<=t).at(-1)[0];
      return Math.max(0,Math.min(serviceSetup[k],Number(previous-t)+jitter[k]+v));
    });
    return charges.reduce((a,b)=>a+b,0);
  });
}
let seed=0x65b07b;
function random(n){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed%n}
const digest=createHash("sha256");
let calls=0,maxPending=0,ties=0,boundary=0,partial=0,zero=0,comparisons=0;
const maxResponses=[0,0,0];
const accepted=[],refused=[];
const ordered=(a,b)=>a[0]<b[0]?-1:a[0]>b[0]?1:0;
function simulate(rows,bounds){
  let previous=-1n,free=0n,queue=[];
  const lines=["release_ns handler pending start_ns finish_ns response_ns margin_ns"];
  for(const [release,i,setup=3000,work=service[i]] of rows){
    if(release===previous)ties++;
    previous=release;
    queue=queue.filter(x=>x>release);
    if(free<release)free=release;
    const start=free+BigInt(setup);
    free=start+BigInt(work);
    queue.push(free);
    const response=Number(free-release);
    maxResponses[i]=Math.max(maxResponses[i],response);
    maxPending=Math.max(maxPending,queue.length);
    assert(queue.length<=3 && start-release<=jitter[i] && response<=bounds[i] && response<=deadlines[i]);
    if(response===bounds[i])boundary++;
    if(setup===0&&work===0)zero++;
    lines.push([release,i,queue.length,start,free,response,deadlines[i]-response].join(" "));
    calls++;
  }
  return lines.join("\n")+"\n";
}
const scratch=mkdtempSync(join(tmpdir(),"clockwing-calendar-")),path=join(scratch,"arrivals.txt");
function compare(rows,files,bounds,checkNative=false){
  const oracle=simulate(rows,bounds);
  const input=rows.map(r=>r.join(" ")).join("\n");
  const actual=mixed(good.src,files,input);
  assert(actual.ok,actual.text.slice(0,150));
  assert.equal(sha(actual.text),sha(oracle));
  digest.update(oracle);
  if(checkNative){
    writeFileSync(path,input);
    assert.equal(sha(native("events/mixed.cws","--simulate",path).trimEnd()),sha(oracle.trimEnd()));
  }
  comparisons++;
}
try{
  for(let us=0;us<1000;us++){
    const phase=us*1000;
    const files={...good.files,"offset.host":good.files["offset.host"].replace("phase 200","phase "+us)};
    const bounds=costs(phase);
    const ok=bounds.every((r,i)=>r<=Math.min(deadlines[i],gaps[i],jitter[i]+service[i]));
    const out=mixed(good.src,files);
    assert.equal(out.ok,ok,"Phase "+us);
    if(!ok){assert(out.text.includes("inconclusive"));refused.push(us); continue}
    accepted.push(us);
    assert.deepEqual(out.text.split("\0").slice(1).map(row=>Number(row.split("\t").at(-2))),bounds);
    if(bounds.some((r,i)=>i<2 && r!==serviceSetup[i]+serviceSetup[2]))partial++;
    // One event one nanosecond early, in both tie orders, or one
    // nanosecond late, at each periodic release in the middle cycle.
    for(const index of [0,1])for(const offset of [-1,0,0,1].entries()){
      const list=periodic(phase,3),t=list[2+index][0]+BigInt(offset[1]);
      if(offset[0]===1)list.unshift([t,2]);else list.push([t,2]);
      compare(list.sort(ordered),files,bounds,us===200);
    }
  }
  assert.equal(accepted.length+refused.length,1000);
  for(let batch=0;batch<16;batch++){
    const list=periodic(200000,200);
    let next=BigInt(random(750000));
    while(next<199000000n){
      list.push([next,2]);
      next+=750000n+BigInt(batch%2?random(250001):0);
    }
    const rows=list.sort(ordered).map(([t,i],n)=>n%37===0?[t,i,0,0]:[t,i,random(3001),random(service[i]+1)]);
    compare(rows,good.files,costs(200000),true);
  }
  const stretched={...good.files};
  for(const f of ["../programs/center.cw","../programs/frames.cw"])
    stretched[f]=stretched[f].replace("every 1ms","every 3000000000us");
  const sparse=periodic(200000,3500,3000000000000n);
  assert(sparse.at(-1)[0]>2n**53n);
  sparse.push([sparse.at(-1)[0]+1n,2]);
  compare(sparse,stretched,costs(200000));
  // New replay starts empty even after a huge timestamp or a refused trace.
  for(const input of ["0 2","0 0\n200001 1","0 0\n0 2\n200000 1\n749999 2","0 0\n200000 1\n1000000 2"]){
    assert(!mixed(good.src,good.files,input).ok);
    assert.equal(mixed(good.src,good.files,good.trace).text,read(good.dir+"timeline.txt"));
  }
}finally{
  try{unlinkSync(path)}catch(e){if(e.code!=="ENOENT")throw e}
  rmdirSync(scratch);
}
const report={service,admitted:accepted.length,first:accepted[0],last:accepted.at(-1),refused:refused.length,
  partial,comparisons,calls,ties,boundary,zero,maxPending,maxResponses,sha256:digest.digest("hex")};
const dest="research/results/mixed.json";
if(process.argv.includes("--check"))assert.deepEqual(report,JSON.parse(read(dest)));
else writeFileSync(dest,JSON.stringify(report,null,2)+"\n");
console.log(report);
