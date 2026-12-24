// Independent I/O models for the three stateful programs. Node 20+, no packages.
// The timer oracle retains absolute timestamps. It never uses the generated
// programs' counter/offset representation or their computed timing reports.
import { readFileSync, writeFileSync, mkdtempSync, rmSync } from "node:fs";
import { tmpdir } from "node:os";
import { join, resolve } from "node:path";
import { spawnSync } from "node:child_process";
import assert from "node:assert/strict";
import { createHash } from "node:crypto";

const kit=process.argv.includes("--kit"), check=process.argv.includes("--check");
const exe=process.platform==="win32"?".exe":"";
const temp=mkdtempSync(join(tmpdir(),"clockwing-blocks-"));
const result={};
function run(cmd,args,input){
  const child=spawnSync(cmd,args,{input,windowsHide:true,maxBuffer:40_000_000});
  if(child.error)throw child.error;
  if(child.status!==0)throw Error(child.stderr.toString());
  return child.stdout;
}
function target(name){
  const root=kit?"blocks/generated/":"dist/blocks/";
  const dir=resolve(root+name);
  let runner=join(dir,"runner"+exe);
  if(kit){
    const lib=join(temp,"lib"+name+".rlib");
    runner=join(temp,name+exe);
    // Match the source build for both sides of the native test interface.
    const options=["--edition=2021","-Copt-level=s","-Coverflow-checks=yes","-Cpanic=abort"];
    run("rustc",[...options,"--crate-name=generated","--crate-type=rlib",join(dir,"task.rs"),"-o",lib]);
    run("rustc",[...options,"tools/runner.rs","--extern","generated="+lib,"-o",runner]);
  }
  const modules=["task.wasm","direct.wasm"].map(f=>new WebAssembly.Instance(
    new WebAssembly.Module(readFileSync(join(dir,f)))).exports);
  const rows=[], replies=[], counts={};
  function next(values,output,fault=0,{valid=1,age=0,start=0,end=start+40,sequence=rows.length,job=rows.length}={}){
    const input=Buffer.alloc(152), reply=Buffer.alloc(129);
    const meta=[job,sequence,valid,age,start,end];
    meta.forEach((v,i)=>input.writeUInt32LE(v,4*i));
    const stereo=name==="stereo";
    values.forEach((v,i)=>stereo?input.writeInt32LE(v,24+4*i):input.writeUInt8(v,24+i));
    reply[0]=fault;
    if(stereo){
      reply.writeInt32LE(output[0],1);reply.writeInt32LE(output[1],5);reply[9]=output[2];
    }else Buffer.from(output).copy(reply,1);
    counts[fault]=(counts[fault]||0)+1;
    for(const [index,guest] of modules.entries()){
      for(let i=0;i<128;i++)if(guest.put(i,input[24+i])<0)throw Error("put failed");
      if(guest.begin(...meta.slice(0,5))!==0||guest.finish(end)!==fault)
        throw Error(name+" status mismatch at row "+rows.length+", guest "+index+", expected "+fault);
      for(let i=0;i<128;i++){
        const got=guest.get(i);
        if(got!==reply[1+i])throw Error(name+" row "+rows.length+" guest "+index+" byte "+i+
          ": expected "+reply[1+i]+", got "+got);
      }
    }
    rows.push(input);replies.push(reply);
    return rows.length;
  }
  function finish(extra){
    const input=Buffer.concat(rows), expected=Buffer.concat(replies);
    const native=run(runner,[],input);
    assert.equal(native.length,expected.length);
    if(!native.equals(expected))throw Error(name+" native differs at byte "+native.findIndex((v,i)=>v!==expected[i]));
    const digest=b=>createHash("sha256").update(b).digest("hex");
    result[name]={...extra,jobs:rows.length,status:counts,input_sha256:digest(input),result_sha256:digest(expected)};
    console.log(name,rows.length,"jobs, native and both WebAssembly targets agree with the independent model");
  }
  return {next,finish};
}

// Each injected fault is isolated, with valid history on both sides.
// In the timed example, end = 133 violates its 142 us work allocation
// including a 10 us commit even though it meets the 200 us task deadline.
function errors(deadline,invalid,timed=false){
  return [[1,{valid:0}], [2,{sequence:0xffffffff}],[3,{},invalid],[6,{start:10,end:9}],
    [7,{end:deadline-9}],[8,{age:deadline-49}],[7,{end:0xffffffff}],[8,{age:0xffffffff}],
    ...(timed?[[6,{start:11}],[7,{end:133}]]:[])];
}
function merge(){
  const {next,finish}=target("merge");
  const no=[0,0], high=[1,1,1];
  // Every four-job word over the complete three-input alphabet.
  for(let word=0;word<8**4;word++){
    next(high,no,1,{valid:0});
    let last=0, turn=1;
    for(let i=0;i<4;i++){
      const code=word>>>(3*i)&7;
      const present=(code&4)?(code&3):0;
      const eligible=present&last;
      const grant=eligible===3?turn:eligible;
      if(eligible===3)turn=3-turn;
      next([code&1,(code>>1)&1,code>>2],[grant&1,grant>>1]);
      last=present;
    }
  }
  next(high,no,1,{valid:0});
  for(const [status,clock,values] of errors(180,[1,2,1])){
    next(high,no);next(high,[1,0]);
    next(values||high,no,status,clock);
  }
  next(high,no);next(high,[1,0]);next(high,[0,1]);
  finish({four_job_words:4096});
}
function pair(){
  const {next,finish}=target("pair");
  const no=[0,0,0,0],high=[1,1];
  let worst=0,ways=0,firstWitness=null;
  function word(offset,signals,sweep){
    next(high,no,1,{valid:0});
    const since=[null,null],before=[false,false];
    for(let i=0;i<4;i++){
      const start=offset[i], at=1000*i+start, ports=[signals>>(2*i)&1,signals>>(2*i+1)&1];
      const out=no.slice();
      for(let k=0;k<2;k++){
        if(!ports[k])since[k]=null;
        else if(since[k]===null)since[k]=at;
        const qualified=since[k]!==null&&at-since[k]>=2000;
        out[k]=+qualified;out[k+2]=+(qualified&&!before[k]);
        before[k]=qualified;
      }
      next(ports,out,0,{start,end:start+132});
      if(sweep&&out[2]){
        const elapsed=at-offset[0]+142;
        if(elapsed>worst){worst=elapsed;ways=0;firstWitness=offset}
        if(elapsed===worst)ways++;
      }
    }
  }
  // The left request stays high. The right request starts one period later.
  for(let n=0;n<11**4;n++)word([0,1,2,3].map(i=>Math.floor(n/11**i)%11),253,true);
  for(let signals=0;signals<256;signals++){
    word([0,10,0,10],signals,false);word([10,0,10,0],signals,false);
  }
  assert.equal(worst,3151);
  next(high,no,1,{valid:0});
  for(const [status,clock,values] of errors(200,[2,1],true)){
    next(high,no);next(high,no);next(high,[1,1,1,1]);
    next(values||high,no,status,clock);
  }
  next(high,no);next(high,no);next(high,[1,1,1,1]);next(high,[1,1,0,0]);
  // New sessions after a discontinuity must accumulate the delay again.
  next(high,no,2,{sequence:0xffffffff,job:0xffffffff});
  next(high,no,0,{sequence:0xffffffff,job:0xffffffff});
  next(high,no,2,{sequence:0,job:0});
  next(high,no);next(high,no);next(high,[1,1,1,1]);
  finish({four_offset_words:11**4,edge_words:512,maximum_us:worst,attaining:ways,first_witness:firstWitness});
}
function stereo(){
  const {next,finish}=target("stereo");
  const fail=[0,0,1];
  // Reconstruct peaks from the last twenty raw samples, no retained peak.
  const history=[];
  function sample(l,r){
    history.unshift([l,r]);
    if(history.length>20)history.pop();
    const [a,b]=[0,1].map(k=>Math.max(0,...history.map((v,i)=>Math.abs(v[k])-50*i)));
    next([l,r],[a,b,+(Math.max(a,b)>=950)]);
  }
  for(let n=-1000;n<=1000;n++){
    sample(n,((n+1000)*997)%2001-1000);
    sample(0,0);
  }
  for(const x of [-1000,-950,-949,0,949,950,1000]){
    sample(x,-x);
    for(let i=0;i<21;i++)sample(0,0);
  }
  for(const [status,clock,values] of errors(150,[0,-1001])){
    sample(1000,-700);
    next(values||[0,0],fail,status,clock);history.length=0;sample(0,0);
  }
  finish({signed_samples_per_channel:2001,decay_sequences:7});
}
try{
  merge();pair();stereo();
  const file="research/results/blocks.json";
  if(check)assert.deepEqual(result,JSON.parse(readFileSync(file,"utf-8")));
  else writeFileSync(file,JSON.stringify(result,null,2)+"\n");
}finally{
  rmSync(temp,{recursive:true,force:true});
}
