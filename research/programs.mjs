// The browser compiler and both executable paths must agree with the
// native build. No browser extension or external JavaScript package is used.
import { readFileSync } from "node:fs";
import { join } from "node:path";
import { createRequire } from "node:module";
import assert from "node:assert/strict";
const [, , folder, work, name, mode] = process.argv;
const {loadEngine} = createRequire(import.meta.url)("../site/engine.js");
const load = name => readFileSync(name, "utf8");
const config = mode === "kit"
  ? JSON.parse(load("workbench/engine.js").split(";\n",1)[0].slice("window.clockwingOffline=".length))
  : { wasm: readFileSync("site/compiler.wasm").toString("base64"), examples: [] };
const {evaluate} = await loadEngine(config);
const source = load("programs/"+name+".cw"), host = load("profiles/local.host");
const spec = JSON.parse(load("programs/examples.json"))[name];
for (const [mode, args] of [[31,[source,spec.calls.join("\n")]],[32,[source]],[0,[source,host]],
                            [9,[source,host]],[25,[source,host]]]) {
  const result = evaluate(mode,...args);
  assert(result.ok,result.text.slice(0,200));
  if (mode===31) assert.equal(result.text,spec.results.join("\n"));
  if (mode===9) assert.equal(result.text,readFileSync(join(folder,"direct.wasm")).toString("hex"));
  if (mode===25) assert.equal(result.text.trimEnd(),load(join(folder,"Origin.lean")).trimEnd());
}
const rows=readFileSync(join(work,"rows")), outputs=readFileSync(join(work,"expected"));
assert.equal(rows.length/152,outputs.length/129);
for (const file of ["direct.wasm","portable.wasm"]) {
  const module = new WebAssembly.Module(readFileSync(join(folder,file)));
  assert.deepEqual(WebAssembly.Module.imports(module),[]);
  const guest = new WebAssembly.Instance(module).exports;
  // Direct guests intentionally keep their memory private. The binary
  // proof checks the declared fixed page. Only the portable build exports it.
  if (file==="direct.wasm") assert.equal(guest.memory,undefined);
  else assert.equal(guest.memory.buffer.byteLength,2*65536);
  for (let row=0; row<rows.length/152; row++) {
    const pos=row*152, get=i=>rows.readUInt32LE(pos+i*4);
    for(let i=0;i<128;i++) assert.equal(guest.put(i,rows[pos+24+i]),0);
    assert.equal(guest.begin(get(0),get(1),get(2),get(3),get(4)),0);
    assert.equal(guest.finish(get(5)),outputs[row*129],name+" "+file+" status at row "+row);
    for(let i=0;i<128;i++) {
      if(guest.get(i)!==outputs[row*129+1+i]) throw Error(name+" "+file+" row "+row+", byte "+i);
    }
  }
  if(file==="portable.wasm") assert.equal(guest.memory.buffer.byteLength,2*65536);
}
