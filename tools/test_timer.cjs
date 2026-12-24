// Run the entire browser census in V8 and compare all counts with the
// independent timestamp oracle in research/timers.py.
const assert=require("node:assert/strict");
const fs=require("node:fs");
const timer=require("../site/timer.js");
const report=JSON.parse(fs.readFileSync("research/results/timers.json"));
const schedule=timer.controller(fs.readFileSync("dist/timed/settle/direct.wasm"));
const {third,fourth,peak,atPeak,matrix}=timer.census(schedule);
assert.deepEqual([third,fourth,peak,atPeak],[report.qualify_third,report.qualify_fourth,
  report.peak_handoff_us,report.responses_us[report.peak_handoff_us]]);
const totals={};
for(let a=0;a<=10;a++)for(let b=0;b<=10;b++)for(let c=0;c<=10;c++)for(let d=0;d<=10;d++){
  const {hit,latency,rows}=schedule([a,b,c,d,0]);
  assert.equal(hit,c>=a?2:3);
  assert.equal(matrix[a][c],hit);
  assert.equal(latency,hit===2?2106+c-a:3106+d-a);
  assert.deepEqual(rows[hit],[1,1,0]);
  assert.deepEqual(rows[4],[0,0,1]);
  totals[latency]=(totals[latency]||0)+1;
}
assert.deepEqual(totals,report.responses_us);
const u=timer.offsetParams(new URLSearchParams("first=1&third=0&fourth=10"));
assert.equal(schedule(u).latency,3115);
assert.match(timer.traceText(u),/0 0 1 0 1 97 1/);
assert.deepEqual(timer.offsetParams(new URLSearchParams("first=-1&third=11&fourth=abc")),[10,0,0,10,0]);
console.log("All 14,641 schedules, 121 cells, edge flags and response bins agree");
