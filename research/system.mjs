// Run the actual guests at every integer offset of one admissible blackout
// shape. This event calendar has no access to the compiler's admission code
// or slot formula. Elapsed time is virtual. It never uses the PC's clock.
import assert from "node:assert/strict";
import { readFileSync, writeFileSync } from "node:fs";
import { createHash } from "node:crypto";
import { join, resolve } from "node:path";
import inspect from "../site/inspector.js";
import meter from "../site/paths.js";

const kit=process.argv.includes("--kit"), check=process.argv.includes("--check");
const path=kit?"systems/generated":"dist/systems";
const digest=b=>createHash("sha256").update(b).digest("hex");
const lines=p=>readFileSync(p,"utf8").replace(/#.*/g,"").split(/\r?\n/)
  .map(s=>s.trim()).filter(Boolean).map(s=>s.split(/\s+/));
function read(name) {
  const file=join("systems",name+".cws");
  const [s,p,m,...tasks]=lines(file);
  const fields=Object.fromEntries([s,p,m].flatMap(a=>a.reduce((r,k,i)=>
    i%2?[...r,[a[i-1],Number(k)]]:r,[])));
  const programs=tasks.map(([,source,profile],i)=>{
    const text=join("systems",source);
    const header=lines(text).find(x=>x[0]==="task");
    const host=Object.fromEntries(lines(join("systems",profile)).map(([k,v])=>[k,Number(v)]));
    const binary=readFileSync(join(path,name==="late"?"strict":name,"task-"+i+".wasm"));
    const h=Number(header[3])*1000, deadline=Number(header[5])*1000;
    return {i,name:header[1],binary,period:h,deadline,jitter:host.jitter*1000,
      phase:host.phase*1000,fresh:Number(header[7]),sha256:digest(binary)};
  });
  return {fields,programs,manifest:digest(readFileSync(file))};
}

// The processor stops for 'loss' consecutive ticks every 'supply' ticks.
// Interruptions may affect either stage. Resuming at a gate never resets
// the processor clock. Adjacent runs use the same timeline.
function serve(t,demand,{supply,loss},offset) {
  while(demand>0) {
    const pos=(t+supply-offset)%supply;
    if(pos<loss)t+=loss-pos;
    else {
      const served=Math.min(demand,supply-pos);
      demand-=served;
      t+=served;
    }
  }
  return t;
}
const ceil=x=>Math.ceil(x/1000);
function round(p,fields,subject,{at,wake,offset,age=0,job=0,input=[]}) {
  const call=subject.call;
  let writes=0,reads=0;
  for(let i=0;i<128;i++) {
    const put=call("put",i,input[i]??0);
    assert.equal(put.value,0);
    writes+=put.count;
  }
  const b=call("begin",job,job,1,age,ceil(wake));
  assert.equal(b.value,0);
  const cpuFirst=fields.entry+fields.opcode*(writes+b.count);
  const gate=serve(at+wake,cpuFirst,fields,offset);
  const clock=ceil(wake)+ceil(gate-at-wake);
  const f=call("finish",clock);
  const out=[];
  for(let i=0;i<128;i++){
    const get=call("get",i);
    reads+=get.count;
    if(i<4)out.push(get.value);
    else assert.equal(get.value,0);
  }
  const cpuLast=fields.exit+fields.opcode*(f.count+reads);
  const handoff=serve(gate,cpuLast,fields,offset);
  const response=handoff-at;
  return {age,offset,at,wake,clock,writes,begin:b.count,finish:f.count,reads,
    status:f.value,out,cpuFirst,cpuLast,gate,handoff,response,margin:p.deadline-response};
}
function boundary(cfg) {
  const {fields,programs:[p]}=cfg;
  const reports=[];
  for(const age of [0,1]) {
    const report={age,offsets:fields.supply,earliest:Infinity,latest:0,
      early:0,equal:0,late:0,first:null};
    for(let offset=0;offset<fields.supply;offset++) {
      const subject=meter.subject(p.binary,inspect);
      const r=round(p,fields,subject,{at:0,wake:p.jitter,offset,age});
      const stale=r.clock-ceil(r.wake)+10+age>p.fresh;
      assert.equal(r.status,stale?8:0);
      assert.deepEqual(r.out,[Number(stale),0,0,0]);
      report.first??=r;
      report.earliest=Math.min(report.earliest,r.response);
      report.latest=Math.max(report.latest,r.response);
      report[r.margin<0?"late":r.margin===0?"equal":"early"]++;
    }
    reports.push(report);
  }
  return {manifest:cfg.manifest,guest:p.sha256,deadline:p.deadline,fields,reports};
}
function calendar(cfg) {
  const {programs,fields}=cfg;
  assert.deepEqual(programs.map(p=>p.name),["Thermal","Merge","Pair"]);
  const horizon=Math.max(...programs.map(p=>p.period));
  const pending=[];
  for(const p of programs) {
    assert.equal(horizon%p.period,0);
    for(let at=p.phase,job=0;at<horizon;at+=p.period,job++) pending.push({p,at,job});
  }
  pending.sort((a,b)=>a.at-b.at);
  const summary=programs.map(p=>({name:p.name,guest:p.sha256,deadline:p.deadline,
    total:0,earliest:Infinity,latest:0,minimumMargin:Infinity,status:{}}));
  let minimumGap=Infinity;
  for(let offset=0;offset<fields.supply;offset++) {
    const engines=programs.map(p=>meter.subject(p.binary,inspect));
    let end=0;
    for(const {p,at,job} of pending) {
      // The input sequence has contention, reset, delayed edges and a
      // deliberate fault. Rotate its disturbance across different releases.
      const k=(job+offset)%10;
      const age=k===7?p.fresh:0;
      const input=[[k%2?70:55],[Number(k>2),Number(k>1),Number(k!==6)],
        [Number(k<7),Number(k>2)]][p.i];
      const wake=offset%2?p.jitter:(offset*37+job*977)%(p.jitter+1);
      const x=round(p,fields,engines[p.i],{at,job,age,input,wake,offset});
      assert.equal(x.status,age?8:0);
      assert.ok(at>=end,"cross-task overlap");
      if(at)minimumGap=Math.min(minimumGap,at-end);
      assert.ok(x.margin>=0,"missed deadline");
      if(p.i===1)assert.ok(!(x.out[0]&&x.out[1]));
      if(p.i===2)assert.ok((!x.out[2]||x.out[0])&&(!x.out[3]||x.out[1]));
      const s=summary[p.i];
      s.total++;
      s.status[x.status]=(s.status[x.status]||0)+1;
      s.earliest=Math.min(s.earliest,x.response);
      s.latest=Math.max(s.latest,x.response);
      s.minimumMargin=Math.min(s.minimumMargin,x.margin);
      end=x.handoff;
    }
    minimumGap=Math.min(minimumGap,horizon-end);
  }
  assert.ok(minimumGap>=0);
  return {manifest:cfg.manifest,fields,horizon,jobsPerOffset:pending.length,minimumGap,summary};
}
const strict=boundary(read("strict")),late=boundary(read("late"));
assert.equal(strict.guest,late.guest);
assert.deepEqual({...strict.fields,exit:strict.fields.exit+1},late.fields);
assert.deepEqual([strict,late].flatMap(u=>u.reports.map(r=>r.first.response)),
                 [57996,58000,57997,58001]);
assert.equal(strict.reports[0].late+strict.reports[1].late+late.reports[0].late,0);
assert.ok(late.reports[1].late>0);
const control=calendar(read("control"));
const data=JSON.stringify({units:"nanoseconds unless clock or age (microseconds)",
  family:"periodic contiguous interruptions, every integer offset",strict,late,control},null,2)+"\n";
const out=resolve("research/results/deadlines.json");
if(check)assert.equal(readFileSync(out,"utf8"),data);
else writeFileSync(out,data);
console.log("Boundary cases",...[strict,late].map(u=>u.reports.map(({early,equal,late})=>[early,equal,late])));
console.log("Three tasks",control.summary.map(({name,total,latest})=>({name,total,latest})),control.minimumGap);
