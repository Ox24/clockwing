// Check the browser calculations against the CLI and the independent calendars.
const assert=require("node:assert/strict");
const fs=require("node:fs");
const {plan,replay}=require("../site/route.js");
const runs=fs.readFileSync("research/results/route-sweep.csv","utf8").trim().split(/\r?\n/).slice(1);
const result=JSON.parse(fs.readFileSync("research/results/route.json"));
const hist={}, history={};let strict=0;
let tested=0;
for(const row of runs){
  const [a,start,stop,expected]=row.split(",");
  for(let b=Number(start);b<Number(stop);b++){
    const r=plan(Number(a),b);
    assert.equal(r.outcome,expected);
    if(expected==="admitted")hist[r.atFan]=(hist[r.atFan]||0)+1;
    if (expected==="admitted") history[r.history]=(history[r.history]||0)+1;
    if (plan(Number(a),b,1850).outcome==="admitted") strict++;
    tested++;
  }
}
assert.equal(tested,750000);
assert.deepEqual(hist,result.admitted_age_counts);
assert.deepEqual(history,result.history_counts);
assert.equal(strict,result.admitted_at_1850);
const paths=["sensor","filter","fan"].map(name=>"dist/networks/"+name+"/direct.wasm");
const modules=paths.map(p=>new WebAssembly.Module(fs.readFileSync(p)));
const samples=fs.readFileSync("networks/temperatures.trace","utf8").split(/\r?\n/).map(x=>x.split("#")[0].trim()).filter(Boolean).map(s=>Number(s.split(" ")[0]));
const asCSV=rows=>Object.keys(rows[0]).join(",")+"\n"+rows.map(x=>Object.values(x).join(",")).join("\n")+"\n";
const reference=fs.readFileSync("dist/networks/replay.csv","utf8");
assert.equal(asCSV(replay(modules,samples,12)),reference);
const ok=replay(modules,samples,-1);
assert.ok(ok.every(x=>x.status==="Ok"));
assert.equal(ok.find(x=>x.node==="Fan"&&x.job===7).output,1);
console.log("Browser formulas match all 750,000 phase pairs and age frequencies. All 65 fault replay rows match.");
