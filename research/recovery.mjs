import {readFileSync,writeFileSync,mkdtempSync,unlinkSync,rmdirSync,existsSync} from "node:fs";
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

// A separate state machine over optional packets and ordered serial numbers.
// Compare every output byte with the native runtime, browser compiler and
// directly executed guest. No wall-clock sample participates in a bound.
const hash=bytes=>createHash("sha256").update(bytes).digest("hex");
const out="research/results/recovery.json";
const dir=mkdtempSync(join(tmpdir(),"clockwing-recovery-"));
const trace=join(dir,"input.cwr");
const raw=(...args)=>execFileSync(cli,args,{maxBuffer:2**24,windowsHide:true,timeout:180000});
const tx="transmit",rx="receive",left="parallel";
const files=Object.fromEntries([tx,rx,left].map(k=>[k,"projects/recovery/"+k+".cw"]));
const samples=Object.fromEntries(Object.entries(files).map(([k,p])=>[k,read(p)]));
const guest={},audit=createHash("sha256");
const stats={guests:{},calls:{[tx]:0,[rx]:0,[left]:0},batches:0,serial_pairs:0,wraps:0,
  serial:{},channels:0,paths:0,skips:0,history:{},events:{},resumed:{},recovery_us:0,
  faults:{},outputs:0,nonzero_outputs:0,weak:{},collisions:{},nested:0};
const statuses=["Missing","Start","First","Next","Gap","Duplicate","Stale","Ambiguous","Hold","Fault"];
const count=(map,k)=>{map[k]=(map[k]??0)+1;};
const empty=()=>Buffer.alloc(128);
const packet=(seq,value,start=false)=>({seq,value,start});
function bytes(p){
  const b=empty();
  if(p){b[0]=1;b[1]=+p.start;b.writeInt32LE(p.seq,2);b.writeInt32LE(p.value,6);}
  return b;
}
function pack(k,d=null){
  const b=empty();b.writeInt32LE(statuses.indexOf(k));b[4]=+(d!==null);b.writeInt32LE(d??0,5);
  return b;
}
function fresh(){return {anchor:null,previous:null,blocked:false};}
function oracle(s,p,fault=0){
  if(fault)return {next:fresh(),kind:"Fault",delta:null};
  const d=p&&s.anchor!==null?(p.seq+256-s.anchor)%256:null;
  const kind=!p?"Missing":p.start?"Start":s.blocked?"Hold":d===null?"First":
    d===0?"Duplicate":d===128?"Ambiguous":d>128?"Stale":d===1?"Next":"Gap";
  const accepted=["Start","First","Gap","Next"].includes(kind);
  const next=accepted?{anchor:p.seq,previous:p,blocked:false}:
      {anchor:s.anchor,previous:null,blocked:s.blocked||kind==="Ambiguous"};
  const delta=kind==="Next"&&s.previous?p.value-s.previous.value:null;
  return {next,kind,delta};
}
function observe(s,p,records,fault=0,gate=fault===7?341:300){
  const r=oracle(s,p,fault), args=p?[true,p.start,p.seq,p.value]:[false,false,0,0];
  records.push({args,input:bytes(p),output:pack(r.kind,r.delta),fault,gate});
  return r;
}
function metadata(i,fault,gate){return [i,i+(fault===2?1:0),+(fault!==1),0,10,gate];}
function compare(name,batch){
  const code=batch.map(({args,fault,gate},i)=>metadata(i,fault,gate).join(" ")+" | "+name+"("+args.join(", ")+")").join("\n");
  writeFileSync(trace,code);
  const run=compiled.play(engine,samples[name],host,code);
  assert.deepEqual(Buffer.from(run.bytes),guest[name]);
  const native=raw("simulate",files[name],"profiles/local.host",trace,"--frames").toString().trimEnd().replaceAll("\r","");
  assert.equal(native,run.frames);
  const rows=native.split("\n");
  assert.equal(rows.length,batch.length);
  for(const [i,t] of batch.entries()){
    const f=rows[i].split("\t");
    assert.deepEqual(f.slice(0,7).map(Number),[...metadata(i,t.fault,t.gate),t.fault]);
    assert.equal(f[7],t.input.toString("hex"));
    assert.equal(f[8],t.output.toString("hex"),name+" row "+i+" "+f[9]);
  }
  stats.calls[name]+=rows.length;
  stats.batches++;
  audit.update(name+"\n"+native+"\n");
  return rows.map(s=>Buffer.from(s.split("\t")[8],"hex"));
}
function exhaustive(){
  for(let base=0;base<256;base+=4){
    const records=[];
    for(let i=base;i<base+4;i++)for(let j=0;j<256;j++){
      const prior=observe(fresh(),packet(i,255-i,true),records).next;
      const r=observe(prior,packet(j,j),records);
      stats.serial_pairs++;
      count(stats.serial,r.kind);
      if(r.delta!==null){
        assert.equal(j,(i+1)%256);
        assert.equal(r.delta,j-(255-i));
        if(j===0)stats.wraps++;
      }
    }
    compare(rx,records);
  }
  assert.equal(stats.wraps,1);
  assert.equal(stats.serial.Next,256);
  assert.equal(stats.serial.Ambiguous,256);
}
function nested(){
  // All four request bits (outer restart and child restart on two calls)
  // crossed with each byte and distinct histories on the right.
  for(let base=0;base<256;base+=32){
    let u=3,v=7,x=3,y=7;
    const records=[];
    for(let a=base;a<base+32;a++)for(let m=0;m<16;m++)for(let i=0;i<2;i++){
      const outer=!!(m&(1<<2*i)),child=!!(m&(2<<2*i));
      const b=(a+m+i+1)%256,l=(a+i)%256;
      const input=empty(),output=empty();
      input.writeInt32LE(l);input.writeInt32LE(b,4);input[8]=+outer;input[9]=+child;
      [outer?3:x,(outer||child)?7:y,u,v].forEach((value,k)=>output.writeInt32LE(value,4*k));
      records.push({args:[l,b,outer,child],input,output,fault:0,gate:78});
      x=y=l;u=v=b;stats.nested++;
    }
    compare(left,records);
  }
}
const effects=["pass","missing","skip","repeat","reorder","start","half","invalid","wrongId","late"];
const faultCode={invalid:1,wrongId:2,late:7};
function sourceFrame(rows,value,request,n,fail=false){
  const first=request||n===null;
  const p=fail?null:packet(first?0:n,value,first);
  const input=empty();input.writeInt32LE(value);input[4]=+request;
  rows.push({args:[value,request],input,output:bytes(p),fault:fail?7:0,gate:fail?141:124});
  return p?(p.seq+1)%256:null;
}
function decode(b,j){
  if(!b[0])return null;
  return {...packet(b.readInt32LE(2),b.readInt32LE(6),!!b[1]),j};
}
function channelBatch(cases){
  const sent=[];
  for(const [label,choices] of cases){
    let n=null;
    for(const [j,kind] of choices.entries()){
      n=sourceFrame(sent,(37*j+19*label+71)%256,kind==="start",n);
    }
  }
  const wire=compare(tx,sent);
  let index=0;
  const records=[];
  for(const [,choices] of cases){
    let state=fresh(),start=-1,resumed=null,waiting=false;
    const archive=[];
    for(const [j,kind] of choices.entries()){
      const f=decode(wire[index++],j);
      archive.push(f);
      if(f.start)start=j;
      // The control channel delivers each epoch boundary once. A replay
      // request can select only ordinary data in the current epoch.
      if(j>=3&&j<=5)count(stats.events,kind);
      if(kind==="skip"){
        stats.skips++;
        if(j===5)waiting=state.blocked;
        continue;
      }
      let p=f;
      if(kind==="missing")p=null;
      if(kind==="repeat"||kind==="reorder"){
        const old=j-(kind==="repeat"?1:2);
        p=old>start?archive[old]:null;
      }
      if(kind==="half")p=packet(((state.anchor??0)+128)%256,f.value);
      const fault=faultCode[kind]??0;
      // The synthetic antipode is injected only against an existing anchor.
      if(kind==="half" && state.anchor===null)p=null;
      const r=observe(state,p,records,fault);
      count(stats.history,r.kind);
      if(fault)count(stats.faults,kind);
      if(r.delta!==null){
        stats.outputs++;
        if(r.delta!==0)stats.nonzero_outputs++;
        assert.equal(p.j,state.previous.j+1);
        assert.equal(r.delta,archive[p.j].value-archive[p.j-1].value);
        assert(!p.start);
        if(j>5&&resumed===null)resumed=j;
      }
      state=r.next;
      if(j===5)waiting=state.blocked;
    }
    assert(resumed!==null);
    if(waiting)assert.equal(resumed,9);
    else assert([6,7].includes(resumed));
    count(stats.resumed,resumed-5);
    // Offset cancels. Elapsed time is from receiver release 5, not
    // from an arbitrary point on the source's or receiver's clock.
    stats.recovery_us=Math.max(stats.recovery_us,(resumed-5)*1000+310);
    stats.channels++;
  }
  compare(rx,records);
}
function channel(){
  let list=[];
  for(const a of effects)for(const b of effects)for(const c of effects){
    list.push([stats.paths++,["start","pass","pass",a,b,c,"pass","pass","start","pass"]]);
    if(list.length===100){channelBatch(list);list=[];}
  }
  assert.equal(list.length,0);
  assert.equal(stats.channels,1000);
  assert.equal(Object.values(stats.resumed).reduce((a,b)=>a+b),1000);
}
function disruptions(){
  const sent=[],records=[];
  let n=null;
  for(let i=0;i<6;i++)n=sourceFrame(sent,32+i,false,n,i===2);
  const wire=compare(tx,sent);
  let s=fresh();
  stats.source_fault=wire.map((data,j)=>{
    const p=decode(data,j);
    const r=observe(s,p,records);
    s=r.next;
    return [r.kind,r.delta];
  });
  assert.deepEqual(stats.source_fault,[["Start",null],["Next",1],["Missing",null],
      ["Start",null],["Next",1],["Next",1]]);
  compare(rx,records);
  // A serial is not a trusted generation timestamp. A receiver with
  // no watchdog and no calls in between cannot distinguish these runs.
  const alias=[];
  for(const distance of [1,257]){
    const x=observe(fresh(),packet(41,32,true),alias);
    const y=observe(x.next,packet((41+distance)%256,47),alias);
    assert.equal(y.delta,15);
  }
  const seen=compare(rx,alias);
  assert.deepEqual(seen.slice(0,2),seen.slice(2));
  stats.collisions={distance:[1,257],same_delta:15};
  // At both sides of the physical handoff limit. The fault erases
  // the staged value rather than advancing the reference.
  const r=[];
  const one=observe(fresh(),packet(17,2,true),r);
  const two=observe(one.next,packet(18,9),r,0,340);
  const bad=observe(two.next,packet(19,5),r,7,341);
  const cold=observe(bad.next,packet(20,25),r);
  const warm=observe(cold.next,packet(21,8),r);
  assert.deepEqual([two.delta,bad.kind,cold.delta,warm.delta],[7,"Fault",null,-17]);
  compare(rx,r);
  const actual="receive(true, true, 17, 10)\nreceive(true, false, 19, 250)";
  const weaker=samples[rx].replace(" restart if status != Status.Next","");
  const unchecked=weaker.replace(/^    ensures \{ result\.status.*\n/m,"");
  const failed=compiled.play(engine,weaker,host,actual);
  const mistaken=compiled.play(engine,unchecked,host,actual);
  assert.deepEqual(failed.statuses,[0,10]);
  assert.deepEqual(mistaken.statuses,[0,0]);
  assert.match(mistaken.summary,/Status.Gap, change: some\(240\)/);
  assert.match(compiled.play(engine,samples[rx],host,actual).summary,/Status.Gap, change: none/);
  stats.weak={serial:[17,19],samples:[10,250],without_check:240,with_check:10};
}
try{
  for(const name of Object.keys(files)){
    const module=compiled.direct(engine,samples[name],host);
    const native=raw("wasm",files[name],"profiles/local.host");
    assert.deepEqual(Buffer.from(module.bytes),native);
    guest[name]=native;
    stats.guests[name]={bytes:native.length,sha256:hash(native)};
  }
  disruptions();
  channel();
  nested();
  exhaustive();
  stats.frames_sha256=audit.digest("hex");
  if(process.argv.includes("--check"))assert.deepEqual(stats,JSON.parse(read(out)));
  else if(process.argv.includes("--write")&&!kit)writeFileSync(out,JSON.stringify(stats,null,2)+"\n");
  else console.log(stats);
  console.log(stats.serial_pairs,"serial pairs,",stats.paths,"channel histories,",stats.calls,"timed calls");
} finally {
  if(existsSync(trace))unlinkSync(trace);
  rmdirSync(dir);
}
