// Independent, task-specific oracle. Node 20+, built-in modules only.
import assert from "node:assert/strict";
import { readFileSync, writeFileSync, mkdirSync } from "node:fs";
import { spawnSync } from "node:child_process";
import { inspect } from "./inspect_wasm.mjs";

const examples=JSON.parse(readFileSync("site/examples.json"));
const rows=10_000;
const seed=0x4517f00d;
let bits=seed;
function random(n){
  bits=(Math.imul(bits,1664525)+1013904223)>>>0;
  return Math.floor(bits*n/4294967296);
}
const tasks={
  rank:{deadline:180, fresh:420, fallback:[0,1,1,1,1], bit:true,
    sample:()=>[random(2),random(2),random(2)],
    normal:([d,r,b],old)=>{
      const [was,n0,n1]=old||[0,0,0];
      const good=Number(d&&r&&!b),open=Number(was&&good),tag=open?n1:n0;
      return [[open,1-open,tag&1,(tag>>1)&1,tag>>2],
        [good,(n0+1-open)%7,(n1+open)%7]];
    }, valid:a=>a.every(n=>n<2), bad:2},
  diverter:{deadline:180, fresh:420, fallback:[0,1], bit:true,
    sample:()=>[random(2),random(2),random(2)],
    normal:([d,r,b],prev)=>{
      const good=Number(d&&r&&!b), open=Number(prev&&good);
      return [[open,1-open],good];
    }, valid:a=>a.every(n=>n<2), bad:2},
  level:{deadline:100,fresh:100,fallback:[0],
    sample:()=>[random(1001)], normal:([x],s)=>{const a=Math.floor((s*3+x)/4);return [[a],a]},
    valid:([x])=>0<=x&&x<=1000, bad:1001},
  envelope:{deadline:110,fresh:110,fallback:[0],
    sample:()=>[random(65536)-32768],normal:([x],s)=>{const a=Math.max(Math.abs(x),s-128);return [[a],a]},
    valid:([x])=>-32768<=x&&x<=32767, bad:-32769},
  thermal:{deadline:200,fresh:220,fallback:[1],outputBit:true,
    sample:()=>[random(166)-40], normal:([x],s)=>{const a=x>55?(x>=65?1:s):0;return [[a],a]},
    valid:([x])=>-40<=x&&x<=125,bad:126},
  limit:{deadline:120,fresh:120,fallback:[0],
    sample:()=>[random(65536)-32768,random(2001)-2000,random(2101)-100],
    normal:([x,l,h])=>[[x<l?l:x>h?h:x],0],
    valid:([x,l,h])=>-32768<=x&&x<=32767&&l>=-2000&&l<=0&&h>=-100&&h<=2000,
    requires:([,l,h])=>l<=h,bad:32768},
};
function buffer(values,bit){
  const b=Buffer.alloc(128);
  values.forEach((v,i)=>bit?b.writeUInt8(v,i):b.writeInt32LE(v,4*i));
  return b;
}

function instance(path){
  const mod=new WebAssembly.Module(readFileSync(path));
  assert.deepEqual(WebAssembly.Module.imports(mod),[]);
  return new WebAssembly.Instance(mod).exports;
}

const compiler=instance("site/compiler.wasm");
const results={rows_per_task:rows,seed,counts:{}};
const structure={};
for(const example of examples){
  const {name,source,profile,trace}=example;
  const dir="dist/"+(example.clocked?"timed/":example.driver?"devices/":example.blocks?"blocks/":"")+name+"/";
  const request=Buffer.from([source,profile,trace].join("\0"));
  const at=compiler.reserve(request.length);
  new Uint8Array(compiler.memory.buffer,at,request.length).set(request);
  for(const [mode,file] of [[0,"admission.txt"],[2,"scan.smt2"],[3,"Scan.lean"],
    [4,"listing.txt"],[5,"replay.txt"],[6,"Timing.lean"],[7,"task.rs"],[15,"Delivery.lean"],[24,"Expansion.lean"],[25,"Origin.lean"]]){
    assert.equal(compiler.evaluate(mode),0);
    const got=Buffer.from(compiler.memory.buffer,compiler.result_ptr(),compiler.result_len()).toString();
    assert.equal(got.trimEnd(),readFileSync(dir+file,"utf8").trimEnd(),name+" compiler "+file);
  }

  const w=instance(dir+"task.wasm");
  const directBytes=readFileSync(dir+"direct.wasm");
  const measured=inspect(directBytes);
  if(!example.clocked && !example.blocks) structure[name]=measured;
  const moduleProof=readFileSync(dir+"Module.lean","utf8");
  assert.deepEqual(JSON.parse(moduleProof.match(/^def published : List Nat := List.flatten (\[.*\])$/m)[1]).flat(),[...directBytes]);
  const direct=instance(dir+"direct.wasm");
  assert.equal(compiler.evaluate(9),0);
  const hex=Buffer.from(compiler.memory.buffer,compiler.result_ptr(),compiler.result_len()).toString();
  assert.equal(hex,directBytes.toString("hex"));
  assert.equal(direct.memory,undefined);
  const proof=readFileSync(dir+"Timing.lean","utf8");
  const words=JSON.parse(proof.match(/^def objectWords : List Nat := (\[.*\])$/m)[1]);
  assert.equal(words[0],0x31565743);
  assert.equal(words.length,7+4*words[6]);
  const cli=dir+"runner"+(process.platform==="win32"?".exe":"");
  const dumped=spawnSync(cli,["--words"],{encoding:"utf8",windowsHide:true});
  assert.equal(dumped.status,0);
  assert.deepEqual(JSON.parse(dumped.stdout),words,name+" native task image");
  assert.deepEqual(words.map((_,i)=>Number(w.word(i))),words,name+" Wasm task image");
  assert.equal(w.word(words.length),-1n);
  assert.equal(w.word(-1),-1n);
  assert.deepEqual(words.map((_,i)=>Number(direct.word(i))),words,name+" direct Wasm table");
  assert.equal(direct.word(-1),-1n);
  assert.equal(direct.word(words.length),-1n);
  assert.equal(direct.put(0,256),-1);
  assert.equal(direct.put(128,0),-1);
  assert.equal(direct.get(-1),-1);
  assert.equal(direct.finish(0),-1);
  assert.equal(w.memory.buffer.byteLength,131072);
  assert.throws(()=>w.memory.grow(1),RangeError);
  assert.equal(w.put(128,0),-1);
  if(example.clocked || example.blocks) continue; // separate timer and reusable block experiments
  assert.equal(w.get(128),-1);
  assert.equal(w.finish(0),-1);
  const a=tasks[name], input=Buffer.alloc(rows*152),expected=Buffer.alloc(rows*129);
  let state=0;
  const counts={};
  for(let i=0;i<rows;i++){
    const cycle=(0xfffffff0+i)>>>0;
    let values=a.sample(), seq=cycle,valid=1,start=random(11),age=random(20),elapsed=start+40;
    switch(random(20)){
      case 0: valid=0;break;
      case 1: seq=(seq-1)>>>0;break;
      case 2: values[0]=a.bad;break;
      case 3: start=10;elapsed=9;break;
      case 4: elapsed=a.deadline-9;break;
      case 5: age=a.fresh-49;break;
      case 6: age=a.fresh-50;break;
      case 7: elapsed=a.deadline-10;age=0;break;
      case 8: elapsed=0xffffffff;break;
      case 9: age=0xffffffff;break;
      case 10: if(name==="limit") values=[0,0,-1];break;
    }
    const meta=[cycle,seq,valid,age,start,elapsed];
    meta.forEach((n,j)=>input.writeUInt32LE(n,152*i+4*j));
    const image=buffer(values,a.bit);
    image.copy(input,152*i+24);
    const fault=!valid?1:seq!==cycle?2:!a.valid(values)?3:
      a.requires&&!a.requires(values)?9:elapsed<start?6:
      elapsed+10>a.deadline?7:age+elapsed-start+10>a.fresh?8:0;
    const [out,next]=fault?[a.fallback,0]:a.normal(values,state);
    state=next;
    counts[fault]=(counts[fault]??0)+1;
    const output=buffer(out,a.bit||a.outputBit);
    expected[129*i]=fault;output.copy(expected,129*i+1);
    for (const guest of [w,direct]) {
      for(let b=0;b<128;b++)guest.put(b,image[b]);
      assert.equal(guest.begin(...meta.slice(0,5)),0);
      assert.equal(guest.begin(...meta.slice(0,5)),-1);
      assert.equal(guest.finish(elapsed),fault,name+" fault row "+i);
      for(let b=0;b<128;b++){
        if(guest.get(b)!==output[b])throw Error(name+" row "+i+" byte "+b);
      }
    }
  }
  const proc=spawnSync(cli,
    {input,maxBuffer:4_000_000,windowsHide:true});
  if(proc.status!==0)throw proc.error??Error(proc.stderr.toString());
  assert.equal(proc.stdout.length,expected.length);
  const first=expected.findIndex((value,i)=>value!==proc.stdout[i]);
  assert.equal(first,-1,name+" standalone byte mismatch at "+first);
  if(process.argv.includes("--vectors")){
    writeFileSync(dir+"inputs.bin",input);
    writeFileSync(dir+"expected.bin",expected);
  }
  console.log(name,rows,"scans agree");
  results.counts[name]=counts;
}
mkdirSync("research/results",{recursive:true});
writeFileSync("research/results/differential.json",JSON.stringify(results,null,2)+"\n");
writeFileSync("research/results/wasm.json",JSON.stringify(structure,null,2)+"\n");
