// Compare the native and WebAssembly front ends. Both accept source text.
// No test, manifest or embedded remark is executed as host code.
"use strict";
const fs=require("node:fs");
const path=require("node:path");
const os=require("node:os");
const {execFileSync}=require("node:child_process");
const assert=require("node:assert/strict");
const {loadEngine}=require("../site/engine.js");
const kit=process.argv.includes("--kit");
const read=p=>fs.readFileSync(p,"utf8");
const config=kit? JSON.parse(read("workbench/engine.js").split(";\n",1)[0].slice("window.clockwingOffline=".length))
   : {wasm:fs.readFileSync("site/compiler.wasm").toString("base64"),examples:[]};
const cli=path.resolve(kit ? "." : "target/release",process.platform==="win32"?"clockwing.exe":"clockwing");
const run=(...args)=>execFileSync(cli,args,{maxBuffer:24*1024*1024});
const text=(...args)=>run(...args).toString().replace(/\r\n/g,"\n").trimEnd();
const success=r=>{assert(r.ok,r.text.slice(0,250));return r.text};
const fail=r=>assert(!r.ok,r.text.slice(0,150));

async function main(){
  const {evaluate,units}=await loadEngine(config);
  const examples=JSON.parse(read("programs/examples.json"));
  const host="profiles/local.host";
  for(const [name,example] of Object.entries(examples)){
    const base="programs/"+name;
    const source=read(base+".cw");
    const checks=read(base+".cwt");
    assert.equal(success(evaluate(32,source)),text("check",base+".cw"));
    assert.equal(success(evaluate(31,source,example.calls.join("\n"))),example.results.join("\n"));
    assert.equal(success(evaluate(36,source,checks)),text("test",base+".cw",base+".cwt"));
    fail(evaluate(36,source,checks+"\ntest wrong { refuse undefined(1); }"));
  }
  for (const program of ["varint","stream"]){
    const file="programs/"+program+".cw";
    assert.equal(success(evaluate(39,read(file))),text("explore",file));
  }
  const short=read("programs/varint.cw").replace("limit 2","limit 1");
  const witness=evaluate(39,short);
  fail(witness);
  assert.match(witness.text,/line 17 · loop still active after 1 iteration/);
  assert.match(witness.text,/encode\(16384\)/);
  fail(evaluate(31,short,"encode(16384)"));
  assert.match(evaluate(39,read("programs/frames.cw")).text,/INCONCLUSIVE/);
  const folder="projects/mailbox/";
  const files=Object.fromEntries(fs.readdirSync(folder).filter(n=>n.endsWith(".cw")).map(n=>[n,read(folder+n)]));
  const work=fs.mkdtempSync(path.join(os.tmpdir(),"cw-files-"));
  for (const name of ["library","periodic","arrival"]){
    const file=folder+name+".cwp", manifest=read(file);
    const linked=success(units(manifest,files));
    const flat=path.join(work,name+".cw");
    run("link",file,flat);
    assert.equal(read(flat),linked);
    fs.unlinkSync(flat);
    assert.equal(success(evaluate(36,linked,read(folder+"cases.cwt"))),text("test",file,folder+"cases.cwt"));
    fail(units(manifest,{}));
    fail(units(manifest+"\nsource types.cw",files));
    fail(units("source ../a.cw",{"../a.cw":files["types.cw"]}));
    const broken=units(manifest,{...files,"storage.cw":files["storage.cw"].replace("xs[i]","typo[i]")});
    fail(broken);
    assert(broken.text.includes("storage.cw:"));
    if(name==="library"){
      fail(units(manifest,files,read(host)));
      continue;
    }
    const guest=path.join(work,name+".wasm");
    const hex=success(evaluate(9,linked,read(host)));
    run("wasm",file,host,guest);
    assert.equal(hex,fs.readFileSync(guest).toString("hex"));
    const proof=success(units(manifest,files,read(host)));
    assert.equal(proof.trimEnd(),text("attest",file,host,guest,"--lean"));
    assert(proof.includes("namespace ProjectProof"));
    assert.notEqual(proof,success(units(manifest+"# changed\n",files,read(host))));
    fs.unlinkSync(guest);
  }
  fs.rmdirSync(work);
  console.log("The CLI and browser agree on calls, tests, project files, guest bytes and proof text.");
}
main().catch(e=>{ console.error(String(e).slice(0,500)); process.exitCode=1; });
