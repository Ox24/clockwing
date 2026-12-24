// Additional direct-target tests outside the five example traces.
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { inspect } from "./inspect_wasm.mjs";

const compiler=new WebAssembly.Instance(new WebAssembly.Module(readFileSync("site/compiler.wasm"))).exports;
const host=readFileSync("profiles/local.host","utf8");
function compile(source){
  const msg=Buffer.from(source+"\0"+host+"\0");
  const ptr=compiler.reserve(msg.length);
  new Uint8Array(compiler.memory.buffer,ptr,msg.length).set(msg);
  const status=compiler.evaluate(9);
  const raw=Buffer.from(compiler.memory.buffer,compiler.result_ptr(),compiler.result_len()).toString();
  assert.equal(status,0,raw.slice(0,200));
  const binary=Buffer.from(raw,"hex");
  return {guest:new WebAssembly.Instance(new WebAssembly.Module(binary)).exports,stats:inspect(binary)};
}

function image(w){return Buffer.from(Array.from({length:128},(_,i)=>w.get(i)));}
function input(w,x,y){
  const b=Buffer.alloc(128);
  b.writeInt32LE(x,1);b.writeInt32LE(y,124);
  for(let i=0;i<128;i++)assert.equal(w.put(i,b[i]),0);
}
const signed=`task Arithmetic period 9000 deadline 6000 fresh 6500
input x : int[-180, 180] at 1
input y : int[-180, 180] at 124
state a : int[-180, 180] = -12
state b : int[-180, 180] = 11
output value : int[-100000,100000] at 3 fallback -713
output switchFlag : bool at 127 fallback true
output last : int[-180,180] at 7 fallback -8
output extreme : int[-2147483648,2147483647] at 11 fallback 2147483647
requires x != -101
let test = x < y || (x == y && x <= 0)
let v = select(test, x*y, (x-y)/-3)
write value = v
write switchFlag = !(x > y) && x >= 0
write last = a
write extreme = select(x <= 0, -2147483648, 2147483647)
next a = b
next b = x
assert x != 77
ensures result(value) == v && y != 111`;

const {guest:w}=compile(signed);
const fallback=Buffer.alloc(128);
fallback.writeInt32LE(-713,3);fallback[127]=1;
fallback.writeInt32LE(-8,7);fallback.writeInt32LE(2147483647,11);
assert.deepEqual(image(w),fallback);
let a=-12,b=11,count=0;
for(const x of [-180,-101,-7,-1,0,1,7,77,180]){
  for(const y of [-180,-1,0,1,7,111,180]){
    const before=image(w);
    input(w,x,y);
    assert.equal(w.begin(count,count,1,100,2),0);
    assert.deepEqual(image(w),before);
    input(w,0,0); // prepared candidate cannot observe new bytes
    const fault=x===-101?9:x===77?5:y===111?10:0;
    assert.equal(w.finish(52),fault);
    assert.equal(w.finish(52),-1);
    if(fault){
      assert.deepEqual(image(w),fallback);a=-12;b=11;
    }else{
      const expected=Buffer.alloc(128);
      expected.writeInt32LE(x<y||x===y&&x<=0?x*y:Math.trunc((x-y)/-3),3);
      expected.writeInt32LE(a,7);expected[127]=Number(x<=y&&x>=0);
      expected.writeInt32LE(x<=0?-2147483648:2147483647,11);
      assert.deepEqual(image(w),expected);[a,b]=[b,x];
    }
    count++;
  }
}
assert.equal(count,63);

const saturated=`task Full period 10000 deadline 10000 fresh 10000
output out : int[-2147483648,2147483647] at 124 fallback -1
`+Array.from({length:255},(_,i)=>"let v"+i+" = "+(i-200)).join("\n")+"\nwrite out = v254\n";
const {guest:full,stats}=compile(saturated);
assert.equal(stats.slots,256);
assert.equal(full.begin(0,0,1,0,0),0);
assert.equal(full.finish(0),0);
assert.equal(image(full).readInt32LE(124),54);

// Valid Wasm outside our subset must still fail closed. These changed
// modules are validated and inspected only. They are never instantiated.
const reference=readFileSync("dist/diverter/direct.wasm");
const needle=Buffer.from([0x20,0,0x41,0x80,1,0x4f]);
const point=reference.indexOf(needle);
assert.ok(point>0);
for(const replacement of [
  [0x03,0x40,0x0b,0x41,0,0x45], // loop
  [0x41,0,0x40,0,0x45,0x45], // memory.grow
  [0x41,0,0x10,1,0x45,0x45], // call
]){
  const altered=Buffer.from(reference);
  altered.set(replacement,point);
  assert.equal(WebAssembly.validate(altered),true);
  assert.throws(()=>inspect(altered),/unsupported operation/);
}
console.log("Direct Wasm passed 63 signed cases and a 256-slot program. Rejected loops, growth and calls.");
