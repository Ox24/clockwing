import {readFileSync,writeFileSync} from "node:fs";
import {resolve} from "node:path";
import {execFileSync} from "node:child_process";
import {createHash} from "node:crypto";
import assert from "node:assert/strict";
import {loadEngine} from "../site/engine.js";
import compiled from "../site/run.js";

// Independent event order and direct frame transfers. This does not use
// the interval formula from RecoveryLink.exact to select a generation.
const kit=process.argv.includes("--kit"), read=file=>readFileSync(file,"utf8");
const config=kit? JSON.parse(read("workbench/engine.js").split(";\n",1)[0].slice("window.clockwingOffline=".length))
   : {wasm:readFileSync("site/compiler.wasm").toString("base64"),examples:[]};
const engine=await loadEngine(config);
const cli=resolve(kit?".":"target/release",process.platform==="win32"?"clockwing.exe":"clockwing");
const raw=(...args)=>execFileSync(cli,args,{maxBuffer:2**24,windowsHide:true,timeout:180000});
const root="projects/recovery/", out="research/results/mailbox-recovery.json";
const endpoints={};
let baseline;
function endpoint(name,profile,phase){
  const source=root+name+".cw", text=read(profile);
  const local=read("profiles/local.host").replace("phase 0\n","phase "+phase+"\n");
  assert.equal(text,local);
  const info=raw("check",source,profile).toString("utf8");
  const [work,jitter,response,deadline]=info.match(/(\d+) us work \+ (\d+) us jitter = (\d+) us \/ (\d+) us deadline/).slice(1).map(Number);
  const period=Number(info.match(/Periodic release every (\d+) us/)[1]);
  const {module,bytes}=compiled.direct(engine,read(source),text);
  assert.deepEqual(Buffer.from(bytes),raw("wasm",source,profile));
  const sha256=createHash("sha256").update(bytes).digest("hex");
  endpoints[name]={phase,period,jitter,work,response,deadline,sha256};
  if(name==="receive"){
    // The local and linked receiver have the same prices but different
    // phases. The deployment word in the guest data must change too.
    const local=raw("wasm",source,"profiles/local.host");
    const differences=Array.from(bytes.keys()).filter(i=>bytes[i]!==local[i]);
    assert.equal(local.length,bytes.length);
    assert.equal(differences.length,1);
    const offset=differences[0];
    assert.deepEqual([local.readUInt32LE(offset),Buffer.from(bytes).readUInt32LE(offset)],[0,phase]);
    baseline={sha256:createHash("sha256").update(local).digest("hex"),offset};
    assert.notEqual(baseline.sha256,sha256);
  }
  const instance=new WebAssembly.Instance(module).exports;
  let index=0;
  return (input,delay=10)=>{
    for(let i=0;i<128;i++)assert.equal(instance.put(i,input[i]),0);
    assert.equal(instance.begin(index,index,1,0,delay),0);
    // Simulate the worst local bound. The 10 us commit follows the gate.
    assert.equal(instance.finish(delay+work-10),0);
    ++index;
    const frame=Buffer.alloc(128);
    for(let i=0;i<128;i++)frame[i]=instance.get(i);
    return frame;
  };
}
const send=endpoint("transmit","profiles/local.host",0);
const receive=endpoint("receive",root+"receiver.host",244);
const tx=endpoints.transmit,rx=endpoints.receive;
assert.deepEqual([tx.period,rx.period,tx.work,rx.work,tx.jitter,rx.jitter],[1000,1000,124,300,10,10]);
assert.deepEqual([tx.response,rx.response,tx.deadline,rx.deadline],[134,310,150,350]);
const err=[-5,5],transport=[0,100],arrivals=[],wakes=[];
for(const e of err){
  for(const time of [0,tx.response])for(const wire of transport)
    arrivals.push({e,time,wire,arrival:e+time+wire});
  for(const j of [0,rx.jitter])wakes.push({e,j,wake:e+j});
}
function latest(times,read){
  let selected=-1;
  for(let i=0;i<times.length;i++)
    if(times[i].arrival+i*tx.period<=read)selected=i;
  return selected;
}
const stats={endpoints,baseline,clock_error_us:5,transport_us:transport,
  single_checks:0,previous:0,current:0,following:0,admitted:[],
  early:null,late:null,pair_checks:0,guest_calls:0,
  max_us:{first:0,second:0,recovery:0}};
for(let phase=0;phase<tx.period;phase++){
  let pass=true;
  for(const a of arrivals)for(const b of arrivals)for(const r of wakes){
    ++stats.single_checks;
    const selected=latest([a,b],phase+r.wake);
    const field=["previous","current","following"][selected+1];
    ++stats[field];
    if(selected!==0){
      const witness={phase,arrival:a.arrival,next:tx.period+b.arrival,wake:phase+r.wake};
      if(selected<0)stats.early=witness;
      else stats.late??=witness;
      pass=false;
    }
  }
  if(pass)stats.admitted.push(phase);
}
assert.deepEqual(stats.admitted,Array.from({length:736},(_,i)=>244+i));
stats.admitted={count:stats.admitted.length,min:stats.admitted[0],max:stats.admitted.at(-1)};
assert.deepEqual([stats.early.phase,stats.early.arrival,stats.early.wake],[243,239,238]);
assert.deepEqual([stats.late.phase,stats.late.next,stats.late.wake],[980,995,995]);

// Run the actual sender once for each of the three generation labels.
// The lower response vertices vary link availability in an abstract
// envelope. No assertion is made that every vertex occurs on a device.
function source(x,begin){
  const v=Buffer.alloc(128);
  v.writeInt32LE(x);
  v[4]=+begin;
  return send(v);
}
const packets=[source(81,true),source(3,false),source(11,false)];
stats.guest_calls=3;
function expected(status,change=null){
  const result=Buffer.alloc(128);
  result.writeInt32LE(status);
  if(change!==null){result[4]=1;result.writeInt32LE(change,5);}
  return result;
}
const ambiguous=Buffer.from(packets[1]);ambiguous.writeInt32LE(128,2);
const audit=createHash("sha256");
for(const a of arrivals)for(const b of arrivals)for(const c of arrivals)
for(const u of wakes)for(const v of wakes){
  const times=[a,b,c];
  const i=latest(times,rx.phase+u.wake);
  const j=latest(times,rx.period+rx.phase+v.wake);
  assert.deepEqual([i,j],[0,1]);
  // Begin each trial with a held receiver. An intact marked frame must
  // restore it. Transfer all 128 output bytes including unused padding.
  assert.deepEqual(receive(packets[0]),expected(1));
  assert.deepEqual(receive(ambiguous),expected(7));
  const first=receive(packets[i],u.j), second=receive(packets[j],v.j);
  assert.deepEqual(first,expected(1));
  assert.deepEqual(second,expected(3,-78));
  stats.guest_calls+=4;
  audit.update(first);audit.update(second);
  const publish=rx.period+rx.phase+v.wake+rx.work;
  const start=-rx.period+rx.phase-5;
  const ages={first:publish-a.e,second:publish-(tx.period+b.e),recovery:publish-start};
  for(const k of Object.keys(ages))stats.max_us[k]=Math.max(stats.max_us[k],ages[k]);
  ++stats.pair_checks;
}
assert.deepEqual(stats.max_us,{first:1564,second:564,recovery:2320});
stats.frames_sha256=audit.digest("hex");
if(process.argv.includes("--check"))assert.deepEqual(stats,JSON.parse(read(out)));
else if(process.argv.includes("--write")&&!kit)writeFileSync(out,JSON.stringify(stats,null,2)+"\n");
else console.log(stats);
console.log(stats.single_checks,"mailbox vertices,",stats.pair_checks,"pairs,",stats.guest_calls,"guest calls");
