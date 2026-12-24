// Count concrete executions in V8. The only controllers used here are
// the supplied examples built with tools/build.py. The experiment exports
// an extra global on a disposable copy. The measured module is never shipped.
const fs=require("node:fs");
const path=require("node:path");
const inspect=require("../site/inspector.js");
const probe=require("../site/paths.js");
const check=require("node:assert/strict");

const bytes=fs.readFileSync(process.argv[2]);
const tasks=["pass","stale","invalid","sequence","late","clock"];
const instrumented=inspect.meteredCopy(bytes);
const result={};
for(const name of tasks){
  const {seed,visit}=probe.run(bytes,inspect,name);
  result[name]=[seed,visit];
}
const test=probe.subject(bytes,inspect);
for(let i=0;i<128;i++){
  const put=test.call("put",i,(i*17)&255);
  const get=test.call("get",i);
  check.equal(put.count,12);
  check.equal(get.count,6);
}
check.equal(test.call("finish",0).value,-1);
check.equal(test.call("begin",5,5,1,0,0).value,0);
check.equal(test.call("begin",5,5,1,0,0).value,-1);
check.equal(test.call("put",128,1).value,-1);
check.equal(test.call("get",128).value,-1);
const target=path.resolve(process.argv[3],"instrumented.wasm");
fs.writeFileSync(target,instrumented,{flag:"wx"});
process.stdout.write(JSON.stringify(result));
