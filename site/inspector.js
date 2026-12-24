// Independent, non-executing inspector for the direct backend's Wasm subset.
"use strict";
const inspectController = (function() {
const assert={
  ok(value,message="unexpected bytecode"){if(!value)throw Error(message);},
  equal(a,b,message="unexpected module structure"){if(a!==b)throw Error(message);}
};
class Reader {
  constructor(bytes) { this.bytes = bytes; this.at=0; }
  done() { return this.at===this.bytes.length; }
  byte() {
    if(this.done())throw Error("unexpected end of module");
    return this.bytes[this.at++];
  }
  u32() {
    let n=0;
    for(let i=0;i<5;i++){
      const b=this.byte();
      n+=(b&127)*2**(7*i);
      if(b<128&&n<=0xffffffff)return n;
    }
    throw Error("malformed length");
  }
  skipSigned(width) {
    for(let i=0;i<width;i++)if(this.byte()<128)return;
    throw Error("malformed literal");
  }
  blob() {
    const n=this.u32();
    if(n>this.bytes.length-this.at)throw Error("incomplete section");
    this.at+=n;
    return this.bytes.subarray(this.at-n,this.at);
  }
  exact(...bytes) {
    for(const b of bytes)assert.equal(this.byte(),b,"outside the expected module layout");
  }
  end() { assert.ok(this.done(),"extra section or bytes"); }
}

// This list excludes loop, branch, call, unreachable, memory growth, bulk
// operations, indirect access, exceptions, floating point and extension sets.
const simple=new Set([0x1b,0x45,0x46,0x47,0x48,0x49,0x4a,0x4b,0x4c,0x4e,0x4f,
  0x53,0x55,0x56,0x71,0x72,0x74,0x7c,0x7d,0x7e,0x7f,0xa7,0xac,0xad]);

function chain(parts){
  if(!parts.length)return ".empty";
  if(parts.length===1)return parts[0];
  const m=parts.length>>1;
  return "(.seq "+chain(parts.slice(0,m))+" "+chain(parts.slice(m))+")";
}

function body(bytes,points){
  const r=new Reader(bytes);
  const declarations=r.u32();
  assert.ok(declarations<=2);
  let locals=0;
  for(let i=0;i<declarations;i++){
    locals+=r.u32();
    assert.ok([0x7e,0x7f].includes(r.byte()));
  }
  assert.ok(locals<=257);
  let total=0;
  // Through and leave bound the longest paths that reach the next instruction
  // or return from the function. Ignore correlations between branch guards.
  function seq(depth=0){
    if(depth>8)throw Error("unexpected control depth");
    let through=0,leave=-Infinity;
    const parts=[];
    for(;;){
      const op=r.byte();
      const start=r.at;
      if(op===0x0b||op===0x05)return {through,leave,stop:op,flow:chain(parts)};
      if(points)points.push(start-1);
      total++;
      if(op===0x04){
        r.exact(0x40); // empty block type
        const yes=seq(depth+1);
        const no=yes.stop===0x05?seq(depth+1):{through:0,leave:-Infinity,stop:0x0b};
        parts.push("(.branch "+(yes.stop===0x05)+" "+yes.flow+" "+(no.flow||".empty")+")");
        assert.equal(no.stop,0x0b);
        leave=Math.max(leave,through+1+Math.max(yes.leave,no.leave));
        through+=1+Math.max(yes.through,no.through);
      }else if(op===0x0f){
        parts.push(".ret");
        leave=Math.max(leave,through+1);
        through=-Infinity;
      }else{
        through++;
        if(op===0x41||op===0x42)r.skipSigned(op===0x41?5:10);
        else if(op===0x20||op===0x21)r.u32();
        else if([0x28,0x2d,0x36,0x3a].includes(op)){r.u32();r.u32();}
        else if(!simple.has(op))throw Error("unsupported operation 0x"+op.toString(16));
        parts.push("(.atom "+op+" ["+[...r.bytes.subarray(start,r.at)].join(",")+"])");
      }
    }
  }
  const paths=seq();
  assert.equal(paths.stop,0x0b);
  r.end();
  const longest=Math.max(paths.through,paths.leave);
  assert.ok(longest>0&&longest<=total);
  return {locals,opcodes:total,path_bound:longest,flow:paths.flow};
}

function inspect(data,proof=""){
  const bytes=new Uint8Array(data);
  assert.ok(bytes.length<1024*1024,"unexpected module size");
  assert.ok(WebAssembly.validate(bytes),"invalid WebAssembly module");
  const file=new Reader(bytes);
  file.exact(0,97,115,109,1,0,0,0);
  const section=id=>{file.exact(id);return new Reader(file.blob());};
  const types=section(1);
  types.exact(4,0x60,2,127,127,1,127,0x60,1,127,1,127,
    0x60,5,127,127,127,127,127,1,127,0x60,1,127,1,126);
  types.end();
  const fs=section(3);fs.exact(5,0,1,2,1,3);fs.end();
  const memory=section(5);memory.exact(1,1,1,1);memory.end();
  const exports=section(7);
  const names=["put","get","begin","finish","word"];
  exports.exact(5);
  for(const [i,name] of names.entries()){
    assert.equal(new TextDecoder().decode(exports.blob()),name);
    exports.exact(0,i);
  }
  exports.end();
  const code=section(10);
  code.exact(5);
  const functions=Object.fromEntries(names.map(name=>[name,body(code.blob())]));
  code.end();
  const dataSection=section(11);
  dataSection.exact(1,0,0x41,0,0x0b);
  const init=dataSection.blob();
  assert.ok(init.length>=528+28&&init.length<=65536);
  const view=new DataView(init.buffer,init.byteOffset,init.length);
  assert.equal(view.getUint32(528,true),0x31565743);
  const slots=view.getUint32(528+24,true);
  assert.ok(slots>=1&&slots<=256);
  assert.equal(init.length,528+4*(7+4*slots));
  dataSection.end();
  file.end();
  const scan=functions.begin.path_bound+functions.finish.path_bound;
  if(proof)return lean(bytes,functions,init,slots,scan,proof);
  for(const f of Object.values(functions))delete f.flow;
  return {bytes:bytes.length,pages:1,slots,functions,scan_path_bound:scan,
    full_transfer_path_bound:scan+128*(functions.put.path_bound+functions.get.path_bound)};
}

function lean(bytes,functions,init,slots,scan,base){
  base=base.replaceAll("\r\n","\n");
  // Avoid a deeply nested literal when elaborating the certificate.
  const chunks=data=>JSON.stringify(Array.from({length:Math.ceil(data.length/48)},(_,i)=>
    [...data.subarray(48*i,48*i+48)]));
  const names=["put","get","begin","finish","word"];
  const symbols=["putFn","getFn","beginFn","finishFn","wordFn"];
  const defs=names.map((name,i)=>"def "+symbols[i]+" : Flow := "+functions[name].flow).join("\n");
  const statements=names.map((name,i)=>"longest "+symbols[i]+" = "+functions[name].path_bound).join(" ∧\n    ");
  return base+`
namespace Artifact
open ClockwingWasm
set_option maxHeartbeats 12000000
set_option maxRecDepth 16384
set_option linter.unusedVariables false

${defs}
def initial : List Nat := List.flatten ${chunks(init)}
def published : List Nat := List.flatten ${chunks(bytes)}

theorem restricted : (${symbols.map(s=>"allowed "+s).join(" && ")}) = true := by decide

theorem exact_bytes :
    moduleBytes ${symbols.join(" ")} ${slots} initial = published := by rfl

theorem counts : ${statements} := by decide

theorem scan_bound (b c : Bool) (x y : Nat)
    (first : Path beginFn b x) (second : Path finishFn c y) : x + y ≤ ${scan} := by
  have f := any_path first
  have s := any_path second
  rw [counts.2.2.1] at f
  rw [counts.2.2.2.1] at s
  omega

#print axioms restricted
#print axioms exact_bytes
#print axioms counts
#print axioms scan_bound
end Artifact
`;
}
// Development experiment only. Write an additional global on a disposable
// copy before each original opcode. Delimiters get no counter update.
// The copy preserves all original indices (the source has no globals).
function size(n){
  const out=[];
  do{const b=n&127;n=Math.floor(n/128);out.push(n?128+b:b)}while(n);
  return out;
}
function blob(bytes){return size(bytes.length).concat(bytes)}
inspect.meteredCopy=function(data){
  inspect(data);
  const bytes=new Uint8Array(data),r=new Reader(bytes);
  r.at=8;
  const section=id=>{r.exact(id);return r.blob()};
  section(1);section(3);section(5);
  const header=Array.from(bytes.subarray(0,r.at));
  const names=Array.from(section(7));
  names[0]++;
  names.push(5,116,105,99,107,115,3,0); // export global 0 as ticks
  const code=new Reader(section(10)),functions=[5];
  code.exact(5);
  for(let i=0;i<5;i++){
    const source=code.blob(),points=[],expanded=[];
    body(source,points);
    let at=0;
    for(const k of points){
      while(at<k)expanded.push(source[at++]);
      expanded.push(0x23,0,0x41,1,0x6a,0x24,0);
    }
    while(at<source.length)expanded.push(source[at++]);
    const part=blob(expanded);
    for(const b of part)functions.push(b);
  }
  code.end();
  const result=Uint8Array.from(header.concat([6,6,1,0x7f,1,0x41,0,0x0b,7],blob(names),
    [10],blob(functions),Array.from(bytes.subarray(r.at))));
  assert.ok(WebAssembly.validate(result),"counter insertion produced invalid code");
  return result;
};
return inspect;
})();
if(typeof module!=="undefined") module.exports=inspectController;
