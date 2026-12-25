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

// Check the streaming decoder against a separately implemented encoder
// and an arithmetic oracle. The format requires the shortest representation.
const from="programs/varint.cw",to="projects/decoder/decode.cw";
const enc=read(from),dec=read(to);
const out="research/results/decoder.json";
const digest=b=>createHash("sha256").update(b).digest("hex");
const audit=createHash("sha256");
const dir=mkdtempSync(join(tmpdir(),"clockwing-decoder-"));
const file=join(dir,"input.cwr");
const stats={guests:{},values:0,widths:[0,0,0],calls:{encode:0,decode:0},idle:0,
  more:0,terminal:{Done:0,Overlong:0,Overflow:0},prefixes:0,guest_reads:0};
const cliBytes=(...args)=>execFileSync(cli,args,{windowsHide:true,timeout:180000,maxBuffer:2**24});
function cross(path,source,lines,name){
  const text=lines.join("\n");
  writeFileSync(file,text);
  const {frames,bytes,statuses}=compiled.play(engine,source,host,text);
  const native=cliBytes("simulate",path,"profiles/local.host",file,"--frames").toString().trimEnd().replaceAll("\r","");
  assert.equal(native,frames);
  assert(statuses.every(v=>v===0));
  const rows=frames.split("\n");
  assert.equal(rows.length,lines.length);
  if(!stats.guests[name]){
    const raw=cliBytes("wasm",path,"profiles/local.host");
    assert.deepEqual(Buffer.from(bytes),raw);
    stats.guests[name]={bytes:raw.length,sha256:digest(raw)};
  }
  stats.calls[name]+=rows.length;
  audit.update(name+"\n"+frames+"\n");
  return rows.map(s=>Buffer.from(s.split("\t")[8],"hex"));
}
function canonical(){
  for(let n=0;n<65536;n+=1024){
    const inputs=Array.from({length:1024},(_,j)=>n+j);
    const packets=cross(from,enc,inputs.map(k=>"encode("+k+")"),"encode");
    const calls=[],wants=[];
    for(const [j,p] of packets.entries()){
      const value=inputs[j];
      const used=p.readInt32LE(12);
      const width=value<128?1:value<16384?2:3;
      assert.equal(used,width);
      stats.widths[width-1]++;
      stats.values++;
      const expected=Buffer.alloc(128);
      expected.writeInt32LE(used,12);
      for(let b=0;b<used;b++){
        const final=b+1===used;
        const x=p.readInt32LE(4*b);
        expected.writeInt32LE(((value>>>(7*b))&127)+(final?0:128),4*b);
        calls.push("decode("+x+","+(b===0)+")");
        const result=Buffer.alloc(128);
        result[0]=final?2:1;
        if(final)result.writeInt32LE(value,4);
        wants.push(result);
      }
      assert.deepEqual(p,expected);
    }
    const replies=cross(to,dec,calls,"decode");
    for(let i=0;i<wants.length;i++)assert.deepEqual(replies[i],wants[i]);
  }
  assert.deepEqual(stats.widths,[128,16256,49152]);
}
function allTerminals(){
  const guest=new WebAssembly.Instance(compiled.direct(engine,dec,host).module).exports;
  let id=0;
  function step(x,first,tag,value=0){
    // All non-variable input bytes remain zero in the fixed guest page.
    if(guest.put(0,x)||guest.put(4,+first)||guest.begin(id,id,1,0,10)||guest.finish(246))
      throw Error("Rejected byte "+id);
    const raw=(guest.get(4)|guest.get(5)<<8|guest.get(6)<<16|guest.get(7)<<24);
    if(guest.get(0)!==tag||raw!==value||guest.get(1)||guest.get(2)||guest.get(3))
      throw Error("Wrong token at byte "+id+" ("+x+", "+first+")");
    id++;
    if(tag===1)stats.more++;
    if(tag===0)stats.idle++;
  }
  step(0,false,0);
  for(let x=0;x<128;x++){
    step(x,true,2,x);stats.terminal.Done++;
    for(let y=0;y<128;y++){
      step(128+x,true,1);
      if(!y){step(y,false,3);stats.terminal.Overlong++;}
      else {step(y,false,2,x+128*y);stats.terminal.Done++;}
      for(let z=0;z<256;z++){
        step(128+x,true,1);step(128+y,false,1);
        if(!z){step(z,false,3);stats.terminal.Overlong++;}
        else if(z>3){step(z,false,4);stats.terminal.Overflow++;}
        else {step(z,false,2,x+128*y+16384*z);stats.terminal.Done++;}
        step(1,false,0);
      }
    }
  }
  // Start a new value at every possible interrupted one- or two-byte prefix.
  for(let a=128;a<256;a++){
    step(a,true,1);step(42,true,2,42);stats.prefixes++;
    for(let b=128;b<256;b++){
      step(a,true,1);step(b,false,1);step(42,true,2,42);stats.prefixes++;
    }
  }
  stats.guest_reads=id;
  assert.deepEqual(stats.terminal,{Done:65536,Overlong:16512,Overflow:4128768});
  assert.equal(stats.prefixes,16512);
}
try{
  canonical();
  allTerminals();
  stats.frames_sha256=audit.digest("hex");
  if(process.argv.includes("--check"))assert.deepEqual(stats,JSON.parse(read(out)));
  else if(process.argv.includes("--write")&&!kit)writeFileSync(out,JSON.stringify(stats,null,2)+"\n");
  else console.log(stats);
  console.log(stats.values,"round trips,",stats.terminal,stats.prefixes,"interrupted prefixes");
} finally {
  if(existsSync(file))unlinkSync(file);
  rmdirSync(dir);
}
