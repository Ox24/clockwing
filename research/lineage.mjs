// Independent, chronological mailbox simulation for projects/trend.
// The implementation under test constructs one whole stream at a time.
// Here, each physical read consults a queue of already sent packets. The
// underlying arithmetic is checked by executing every reviewed guest.
import {readFileSync,writeFileSync,mkdtempSync,unlinkSync,rmdirSync} from "node:fs";
import {resolve,join} from "node:path";
import {tmpdir} from "node:os";
import {createHash} from "node:crypto";
import {execFileSync} from "node:child_process";
import assert from "node:assert/strict";
import {loadEngine} from "../site/engine.js";

const kit=process.argv.includes("--kit"), read=file=>readFileSync(file,"utf8");
const config=kit? JSON.parse(read("workbench/engine.js").split(";\n",1)[0].slice("window.clockwingOffline=".length))
   : {wasm:readFileSync("site/compiler.wasm").toString("base64"),examples:[]};
const engine=await loadEngine(config);
const cli=resolve(kit?".":"target/release",process.platform==="win32"?"clockwing.exe":"clockwing");
const folder="projects/trend/", generated=kit?folder+"generated/":"dist/trend/";
const manifest=read(folder+"trend.route"), names=["observe","difference","classify"];
const files=Object.fromEntries(names.flatMap(n=>[n+".cw",n+".host"]).map(k=>[k,read(folder+k)]));
const native=path=>execFileSync(cli,["route",folder+"trend.route","--lineage",path],
  {encoding:"utf8",windowsHide:true,maxBuffer:2**24,timeout:60000}).replace(/\r\n/g,"\n").trimEnd();
const sha=data=>createHash("sha256").update(data).digest("hex");
function checked(result){
  assert.ok(result.ok,result.text.slice(0,180));
  return result.text;
}
const guests=names.map((n,i)=>{
  const raw=readFileSync(generated+"task-"+i+".wasm");
  assert.deepEqual(Buffer.from(checked(engine.evaluate(9,files[n+".cw"],files[n+".host"])),"hex"),raw);
  const module=new WebAssembly.Module(raw);
  assert.deepEqual(WebAssembly.Module.imports(module),[]);
  return {module,sha256:sha(raw)};
});
assert.equal(checked(engine.route(manifest,files)).trimEnd(),read(generated+"report.txt").trimEnd());
assert.equal(checked(engine.route(manifest,files,"certificate")),read(generated+"Route.lean"));
for(const [edited,f,why] of [
  [manifest.replace("1978","1977"),files,/HISTORY/],
  [manifest.replace("20 116","20 117"),files,/AMBIGUOUS/],
  [manifest,{...files,"classify.cw":files["classify.cw"].replace("978us","977us")},/STALE/],
  [manifest,{...files,"difference.cw":files["difference.cw"].replace("history 1","history 0")},/history 0/],
  [manifest,{},/missing/]
]){
  const rejected=engine.route(edited,f);
  assert.equal(rejected.ok,false);
  assert.match(rejected.text,why);
}

const fields="node,job,nominal_us,expected,received,origin,guard_age_us,actual_age_us,status,output,dropped,read_us,handoff_us,oldest_input,newest_input,oldest_age_us,newest_age_us";
const stats={guests:guests.map(g=>g.sha256),traces:0,loss_patterns:0,sensitivity:0,extended:0,
  jobs:0,good:0,invalid:0,sequence:0,dropped:0,first_after_reset:0,exact_age:0,
  largest_age:[0,0,0],largest_current:[0,0,0],native:0,answers:[0,0,0,0]};
const digest=createHash("sha256");
const at=k=>37+500*k;
const limits=[80,120,150],ageLimits=[80,500,978],historyLimits=[80,1216,1978];
const image=Buffer.alloc(128);
function guest(machine,input,expected,received,valid,age,start,gate,status,output){
  for(let i=0;i<4;i++)assert.equal(machine.put(i,(input>>>(8*i))&255),0);
  assert.equal(machine.begin(expected??0,received??0,+valid,age??0,start),0);
  assert.equal(machine.finish(gate),status);
  image.writeInt32LE(output);
  for(let i=0;i<128;i++)assert.equal(machine.get(i),image[i]);
}

function simulate(samples){
  const machines=guests.map(o=>new WebAssembly.Instance(o.module).exports);
  const timeline=[], routes=[[],[],[]], csv=[[],[],[]];
  let prev=null, faulted=false;
  for(let i=0;i<3;i++){
    const period=[500,750,1000][i], first=[40,200,410][i];
    for(let k=0;first+period*k<samples.length*500;k++){
      const tick=first+period*k, read=tick+(i===0?-3:13);
      timeline.push({i,k,tick,read});
    }
  }
  for(const {i,k,tick,read} of timeline.sort((a,b)=>a.read-b.read)){
    const handoff=read+[28,40,92][i], start=i===0?0:10;
    assert.ok(handoff-tick+3<=limits[i]);
    let input=0, expected=null,received=null,origin=null,dead=false,lost=false,old=null;
    if(i===0){
      [input,lost]=samples[k];
      old=origin=k;
    }else{
      // The last scheduled packet defines the generation that should
      // have arrived. Lost sends leave the previous generation visible.
      const packets=routes[i-1];
      while(packets.length>1&&packets[1].arrival<=read&&
        (!packets[1].lost||packets[0].lost))packets.shift();
      for(const q of packets){
        if(q.arrival>read)break;
        expected=q.k;
        if(!q.lost){
          received=q.k;
          origin=q.origin;
          old=q.old;
          input=q.output;
        }
      }
      assert.notEqual(expected,null);
      dead=origin===null;
      if(expected!==received)origin=null;
    }
    const status=dead?1:expected!==received?2:0;
    const age=origin===null?null:read-at(origin);
    const current=origin===null?null:handoff-at(origin);
    let output=0;
    if(!status){
      output=input;
      if(i===1){
        output-=prev?.value??0;
        old=prev?.generation??origin;
        prev={generation:origin,value:input};
        if(faulted)stats.first_after_reset++;
        faulted=false;
      }
      if(i===2)output=input>12?3:input< -12?2:1;
      stats.good++;
    }else{
      old=null;
      if(i===1){prev=null;faulted=true}
      if(status===1)stats.invalid++;else stats.sequence++;
    }
    const oldest=old===null?null:handoff-at(old);
    guest(machines[i],input,expected,received,!dead,age,start,start+handoff-read-10,status,output);
    if(lost)stats.dropped++;
    if(status===0){
      assert.ok(oldest<=historyLimits[i]&&current<=ageLimits[i]);
      stats.largest_age[i]=Math.max(stats.largest_age[i],oldest);
      stats.largest_current[i]=Math.max(stats.largest_current[i],current);
      if(i===2&&oldest===1978&&current===978)stats.exact_age++;
    }
    csv[i].push([names[i],k,tick,expected,received,origin,current,current,
      ["Ok","Invalid","Sequence"][status],output,+lost,read,handoff,old,origin,oldest,current]
      .map(x=>x??"-").join(","));
    if(i<2)routes[i].push({k,origin,old,output,lost,arrival:handoff+[116,80][i]});
    stats.jobs++;
  }
  return [fields,...csv.flat()].join("\n");
}

const tmp=mkdtempSync(join(tmpdir(),"clockwing-samples-")), path=join(tmp,"input.trace");
function compare(samples,checkNative=false){
  const trace=samples.map(([n,lost])=>n+(lost?" lost observe":"")).join("\n")+"\n";
  const expected=simulate(samples);
  const result=checked(engine.route(manifest,files,"lineage",trace)).trimEnd();
  assert.equal(sha(result),sha(expected),"lineage mismatch in trace "+stats.traces);
  const ordinary=checked(engine.route(manifest,files,"replay",trace)).trimEnd();
  assert.equal(sha(ordinary),sha(result.split("\n").map(row=>row.split(",").slice(0,11).join(",")).join("\n")));
  digest.update(result+"\n");
  if(checkNative){
    writeFileSync(path,trace);
    assert.equal(sha(native(path)),sha(result));
    stats.native++;
  }
  stats.traces++;
  return result;
}
try{
  stats.examples={};
  for(const name of ["first","second","lost"]){
    const sample=read(folder+name+".trace").trim().split(/\r?\n/).map(x=>[Number(x.split(" ")[0]),x.includes("lost")]);
    const csv=compare(sample,true);
    assert.equal(csv,read(generated+name+".csv").trimEnd());
    if(name!=="lost")stats.examples[name]=csv.split("\n");
  }
  for(let mask=0;mask<256;mask++){
    // Every loss pattern on eight consecutive sends. Six later sends
    // are loss-free to exercise the first successful call after reset.
    const input=Array.from({length:14},(_,k)=>[(k*61+3)%256,k<8&&!!(mask&(1<<k))]);
    compare(input,mask%8===0);
    stats.loss_patterns++;
  }
  for(let earlier=0;earlier<256;earlier++){
    const result=compare([15,earlier,15,128,15,15].map(n=>[n,false]),earlier%8===0);
    stats.answers[+result.split("\n").at(-1).split(",")[9]]++;
    stats.sensitivity++;
  }
  assert.deepEqual(stats.answers,[0,25,115,116]);
  let seed=42;
  function byte(){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed>>>24}
  for(const loss of [0,1,13,64,128,255,256]){
    const input=Array.from({length:4096},()=>[byte(),byte()<loss]);
    compare(input,true);
    stats.extended++;
  }
  stats.sha256=digest.digest("hex");
  const file="research/results/lineage.json";
  if(process.argv.includes("--check"))assert.deepEqual(stats,JSON.parse(read(file)));
  else writeFileSync(file,JSON.stringify(stats,null,2)+"\n");
  console.log(stats);
}finally{
  try{unlinkSync(path)}catch(e){if(e.code!=="ENOENT")throw e}
  rmdirSync(tmp);
}
