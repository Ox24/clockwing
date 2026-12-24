// Check the browser calculations against the CLI and the independent calendars.
const assert=require("node:assert/strict");
const fs=require("node:fs");
const path=require("node:path");
const crypto=require("node:crypto");
const {execFileSync}=require("node:child_process");
const cli=path.resolve("target/release",process.platform==="win32"?"clockwing.exe":"clockwing");
const run=(route,...args)=>execFileSync(cli,["route","networks/"+route+".route",...args],{encoding:"utf8",maxBuffer:8<<20});
const {plan,replay,count}=require("../site/route.js");
const runs=fs.readFileSync("research/results/route-sweep.csv","utf8").trim().split(/\r?\n/).slice(1);
const result=JSON.parse(fs.readFileSync("research/results/route.json"));
const strictCSV=run("tight","--sweep");
assert.equal(crypto.createHash("sha256").update(strictCSV).digest("hex"),result.strict_sweep_sha256);
const exact=[];
for(const row of strictCSV.trim().split(/\r?\n/).slice(1)){
  const [a,start,stop,expected]=row.split(",");
  assert.equal(1000*Number(a)+Number(start),exact.length);
  for(let b=Number(start);b<Number(stop);b++)exact.push(expected);
}
assert.equal(exact.length,750000);
const hist={}, history={};let strict=0;
let tested=0;
for(const row of runs){
  const [a,start,stop,expected]=row.split(",");
  for(let b=Number(start);b<Number(stop);b++){
    const r=plan(Number(a),b);
    assert.equal(r.outcome,expected);
    if(expected==="admitted")hist[r.atFan]=(hist[r.atFan]||0)+1;
    if (expected==="admitted") history[r.history]=(history[r.history]||0)+1;
    const tighter=plan(Number(a),b,1850);
    assert.equal(tighter.outcome,exact[Number(a)*1000+b]);
    if (tighter.outcome==="admitted") strict++;
    if (r.outcome==="admitted"){
      assert.equal(r.history,r.atFan+1000);
      assert.equal(r.separate,r.atFan+250);
    }
    tested++;
  }
}
assert.equal(tested,750000);
assert.deepEqual(hist,result.admitted_age_counts);
assert.deepEqual(history,result.history_counts);
assert.equal(strict,result.admitted_at_1850);
for(let limit=0,expected=0;limit<=2000;limit++){
  expected+=history[limit]||0;
  assert.equal(count(limit),expected,"analytical count at "+limit);
}
const paths=["sensor","filter","fan"].map(name=>"dist/networks/"+name+"/direct.wasm");
const modules=paths.map(p=>new WebAssembly.Module(fs.readFileSync(p)));
const samples=fs.readFileSync("networks/temperatures.trace","utf8").split(/\r?\n/).map(x=>x.split("#")[0].trim()).filter(Boolean).map(s=>Number(s.split(" ")[0]));
const asCSV=rows=>Object.keys(rows[0]).join(",")+"\n"+rows.map(x=>Object.values(x).join(",")).join("\n")+"\n";
const reference=fs.readFileSync("dist/networks/replay.csv","utf8");
assert.equal(asCSV(replay(modules,samples,12)),reference);
const ok=replay(modules,samples,-1);
assert.ok(ok.every(x=>x.status==="Ok"));
assert.equal(ok.find(x=>x.node==="Fan"&&x.job===7).output,1);
// Compare every possible single loss, including the first transmission
// and samples that the filter would have skipped. Also inject bad values.
const scratch=fs.mkdtempSync("dist/networks/test-");
const file=path.join(scratch,"samples.trace");
let rows=0;
function compare(values,lost){
  fs.writeFileSync(file,values.map((v,i)=>v+(lost===i?" lost Probe":"")).join("\n")+"\n");
  const actual=replay(modules,values,lost);
  assert.equal(asCSV(actual),run("cooling","--replay",file));
  rows+=actual.length;
}
try{
  for(let lost=-1;lost<samples.length;lost++)compare(samples,lost);
  const irregular=[-2147483648,2147483647,-401,-400,-399,-1,0,1,1249,1250,1251];
  for(let lost=-1;lost<irregular.length;lost++)compare(irregular,lost);
}finally{
  if(fs.existsSync(file))fs.unlinkSync(file);
  fs.rmdirSync(scratch);
}
console.log("Both phase maps and age frequencies agree. All",rows,"native and WebAssembly replay rows match.");
