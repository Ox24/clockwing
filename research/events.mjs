// Independent admission and trace oracles for the sporadic examples.
// The grid is a sensitivity experiment over invented target contracts.
// Its ratios are not probabilities of timely execution on hardware.
import assert from "node:assert/strict";
import {createHash} from "node:crypto";
import {readFileSync, writeFileSync, mkdtempSync, unlinkSync, rmdirSync} from "node:fs";
import {tmpdir} from "node:os";
import {join, resolve} from "node:path";
import {createRequire} from "node:module";
import {execFileSync} from "node:child_process";
const {loadEngine} = createRequire(import.meta.url)("../site/engine.js");
const kit=process.argv.includes("--kit");
const read=name=>readFileSync(name,"utf8");
const config=kit ? JSON.parse(read("workbench/engine.js").split(";\n",1)[0].slice("window.clockwingOffline=".length))
                 : {wasm: readFileSync("site/compiler.wasm").toString("base64"),examples:[]};
const {events,project,evaluate}=await loadEngine(config);
const base=read("events/streams.cws"), host=read("events/events.host");
const folder=kit ? "events/generated/streams" : "dist/events/streams";
const review=JSON.parse(read("research/results/events-review.json"));
const cli=resolve(kit ? "." : "target/release",process.platform==="win32"?"clockwing.exe":"clockwing");
const files={"events.host":host};
function sha(bytes){return createHash("sha256").update(bytes).digest("hex")}
assert.equal(review.manifest_sha256,sha(base));
for (const [j,task] of review.tasks.entries()){
  files[task.source]=read("events/"+task.source);
  assert.equal(sha(files[task.source]),task.sha256.source);
  assert.equal(sha(host),task.sha256.profile);
  assert.equal(sha(readFileSync(folder+"/task-"+j+".wasm")),task.sha256.binary);
}
const ordinary=events(base,files);
assert(ordinary.ok,ordinary.text.slice(0,200));
const [summary,...tasks]=ordinary.text.split("\0");
assert.equal(summary,read(folder+"/schedule.txt"));
assert.equal(tasks.length,review.tasks.length);
for (const [j,row] of tasks.entries()){
  assert.equal(row.split("\t").at(-1),readFileSync(folder+"/task-"+j+".wasm").toString("hex"));
}
const proof=events(base,files,true);
assert(proof.ok,proof.text.slice(0,200));
assert(sha(proof.text)===sha(read(folder+"/System.lean")));
assert(!project(base,files).ok);
assert(!events(base,files,"0 1\n749999 1").ok);
assert(!events(base,files,"0 1 3001 1").ok);
assert(!events(base,files,"0 1 1000 23013").ok);
// Count service ticks one at a time, independently of the compiler's
// closed form. The maximum outage begins at the start of each window.
function elapsed(demand,loss){
  let t=0;
  while(demand>0){
    if(t%5000>=loss)demand--;
    t++;
  }
  return t;
}
const costs=loss=>review.tasks.map(t=>elapsed(6000+1500+4*(12*128+t.opcodes.joint+6*128),loss));
const service=costs(1000);
const deadline=[160000,210000],gap=[500000,750000];
const extreme=base.replace("fifo 3000","fifo 5994");
assert(events(extreme,files).ok);
const bad=events(extreme.replace("entry 6000","entry 6001"),files);
assert(!bad.ok && bad.text.includes("deficit 1 ns"),bad.text);
const studies=[];
let accepted=0,isolated=0,total=0;
for(let loss=0;loss<=1800;loss+=300){
  const [a,b]=costs(loss);
  let admits=0;
  for(let jitter=15;jitter<=38;jitter++){
    const profile=host.replace("jitter 35","jitter "+jitter);
    for(const entry of review.tasks){
      const local=evaluate(0,files[entry.source],profile);
      assert(local.ok,local.text);
    }
    const localFiles={...files,"events.host":profile};
    for(let setup=0;setup<=8000;setup+=250){
      const request=base.replace("loss 1000","loss "+loss).replace("fifo 3000","fifo "+setup);
      // Try both tie orders. Both must meet all per-job bounds at
      // maximum elapsed times. The theorem lifts this to all prefixes.
      const bounds=[];
      for (const sequence of [[0,1],[1,0]]) {
        let wall=0;
        for(const who of sequence){
          wall+=setup;
          bounds.push(wall<=1000*jitter);
          wall+=[a,b][who];
          bounds.push(wall<=deadline[who], wall<=gap[who]);
        }
      }
      const result=events(request,localFiles);
      assert.equal(result.ok,bounds.every(Boolean),request+" "+profile+" "+result.text.slice(0,160));
      if (result.ok){
        assert(result.text.includes("response ≤ "+(a+b+2*setup)+" ns"));
        admits++;
      } else {
        assert(result.text.includes("start jitter"),result.text.slice(0,160));
      }
      total++; isolated++;
    }
  }
  studies.push({loss,service:[a,b],accepted:admits,refused:24*33-admits});
  accepted+=admits;
}
const grid={total,isolated,accepted,refused:total-accepted,by_loss:studies};
// Generate independent interleavings. Include long queues of arrivals
// over time, complete idleness, coincident releases and zero-cost jobs.
let seed=0x5E71F04A;
function rand(n){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed%n}
let calls=0,maxPending=0,maxResponse=0,atBound=0,simultaneous=0;
const digest=createHash("sha256");
const scratch=mkdtempSync(join(tmpdir(),"cw-streams-"));
try {
  for(let batch=0;batch<32;batch++){
    const rows=[],expected=["release_ns handler pending start_ns finish_ns response_ns margin_ns"];
    let server=0,prior=-1;
    const queue=[],next=[0,0];
    for(let n=0;n<2048;n++){
      const release=Math.min(...next);
      const i=next[0]===next[1] ? rand(2) : Number(next[0]>next[1]);
      if(prior===release)simultaneous++;
      prior=release;
      next[i]=release+gap[i]+(batch%4===0 ? 0 : rand(250001));
      const full=batch%2===0 || n%5===0;
      const a=full ? 3000 : rand(3001);
      const d=full ? service[i] : n%123===0 ? 0 : rand(service[i]+1);
      rows.push([release,i,...(full ? [] : [a,d])].join(" "));
      while(queue.length && queue[0]<=release)queue.shift();
      const start=Math.max(release,server)+a;
      const finish=start+d;
      const response=finish-release;
      queue.push(finish);
      server=finish;
      maxPending=Math.max(maxPending,queue.length);
      maxResponse=Math.max(maxResponse,response);
      if(response===51960)atBound++;
      expected.push([release,i,queue.length,start,finish,response,deadline[i]-response].join(" "));
      calls++;
    }
    const oracle=expected.join("\n")+"\n";
    const text=rows.join("\n");
    const computed=events(base,files,text);
    assert(computed.ok,computed.text.slice(0,200));
    assert(sha(computed.text)===sha(oracle));
    const path=join(scratch,"arrivals.txt");
    writeFileSync(path,text);
    const native=execFileSync(cli,["events","events/streams.cws","--simulate",path],{encoding:"utf8"});
    assert(sha(native.trimEnd())===sha(oracle.trimEnd()));
    digest.update(oracle);
  }
} finally {
  try { unlinkSync(join(scratch,"arrivals.txt")) } catch (e) {if(e.code!=="ENOENT")throw e}
  rmdirSync(scratch);
}
assert.equal(maxPending,2);
assert.equal(maxResponse,51960);
const report={service,grid,timeline:{calls,maxPending,maxResponse,atBound,simultaneous,sha256:digest.digest("hex")}};
const file="research/results/events.json";
if(process.argv.includes("--check"))assert.deepEqual(report,JSON.parse(read(file)));
else writeFileSync(file,JSON.stringify(report,null,2)+"\n");
console.log({total,isolated,accepted,refused:grid.refused,...report.timeline});
