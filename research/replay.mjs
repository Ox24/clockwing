// A three-state function has six (state, input) edges and 3^6 complete
// transition tables. Inject an incorrect return on one edge at a time.
// The independent oracle tries all seven words of length zero through two.
// A shortest path to a state is simple, so these exhaust reachability.
import {readFileSync,writeFileSync,mkdtempSync,existsSync,unlinkSync,rmdirSync} from "node:fs";
import {resolve,join} from "node:path";
import {tmpdir} from "node:os";
import {createHash} from "node:crypto";
import {execFileSync,spawnSync} from "node:child_process";
import assert from "node:assert/strict";
import {loadEngine} from "../site/engine.js";
const kit=process.argv.includes("--kit"), read=file=>readFileSync(file,"utf8");
const config=kit? JSON.parse(read("workbench/engine.js").split(";\n",1)[0].slice("window.clockwingOffline=".length))
   : {wasm:readFileSync("site/compiler.wasm").toString("base64"),examples:[]};
const engine=await loadEngine(config);
const cli=resolve(kit?".":"target/release",process.platform==="win32"?"clockwing.exe":"clockwing");
const words=[[],[0],[1],[0,0],[0,1],[1,0],[1,1]];
function source(table,at,bit){
  return `type Node = int[0..=2];
const edges: [Node; 6] = [${table.join(", ")}];
fn hop(bit: bool) -> int[0..=3]
    ensures { result == after(pos) }
{
    state pos: Node = 0;
    let bad = pos == ${at} && bit == ${Boolean(bit)};
    pos = edges[pos * 2 + if bit { 1 } else { 0 }];
    return if bad { 3 } else { pos };
}
`;
}
const test=bits=>"test path { "+bits.map(b=>"accept hop("+!!b+");").join(" ")+" }";
const folder=mkdtempSync(join(tmpdir(),"Clockwing replay "));
const input=join(folder,"graph.cw"), file=join(folder,"saved.cwt"), batch=join(folder,"cases.jsonl");
const result={tables:0,programs:0,prefixes:0,exported:0,unreachable:0,calls:[0,0,0],
  native:0,lean:0,shortened:0,reversed:0,repaired:0};
const digest=createHash("sha256");
const cases=[], labels=[];
try {
  for (let table=0;table<729;table++) {
    const edges=Array.from({length:6},(_,k)=>Math.floor(table/(3**k))%3);
    result.tables++;
    for (let at=0;at<3;at++) for (let bit=0;bit<2;bit++) {
      const bad=source(edges,at,bit), fixed=bad.replace("if bad { 3 } else { pos }","pos");
      const paths=words.filter(xs=>xs.reduce((state,b)=>edges[2*state+b],0)===at);
      const expected=paths.length?[...paths[0],bit]:null;
      result.prefixes+=words.length;
      const answer=engine.evaluate(48,bad,"hop");
      assert.equal(answer.ok,false);
      const [why,saved,extra]=answer.text.split("\0");
      assert.equal(extra,undefined);
      assert.match(why,/postcondition of hop · slot [0-9]+/);
      const slot=+why.match(/slot ([0-9]+)/)[1];
      assert.ok(slot<256);
      assert.ok(why.includes("bit = "+bit+", old pos = "+at));
      assert.equal(!!saved,!!expected,why);
      // The native executable must fail the check even if it writes a test.
      writeFileSync(input,bad);
      const run=spawnSync(cli,["explore",input,"hop","--save-case",file],{encoding:"utf8",timeout:20000});
      assert.equal(run.status,1,run.error?.message||run.stderr);
      assert.equal(run.stdout,"");
      assert.ok(run.stderr.replaceAll("\r","").includes(why),
        "Native and browser reports differ for table "+table+" edge "+at+","+bit+"\n"+why+"\n"+run.stderr);
      assert.equal(existsSync(file),!!expected);
      if (saved) {
        assert.equal(read(file),saved);
        unlinkSync(file);
      }
      result.native++;
      result.programs++;
      if (expected) {
        const bits=Array.from(saved.matchAll(/accept hop\((true|false)\);/g),m=>+(m[1]==="true"));
        assert.deepEqual(bits,expected);
        const attempt=engine.evaluate(36,bad,saved);
        assert.equal(attempt.ok,false);
        assert.match(attempt.text,/Postcondition/);
        assert.ok(attempt.text.includes("line "+(2+bits.length)+" "));
        assert.ok(engine.evaluate(36,fixed,saved).ok);
        assert.ok(engine.evaluate(39,fixed,"hop").ok);
        result.exported++;
        result.calls[bits.length-1]++;
        result.repaired++;
        if (bits.length>1) {
          assert.ok(engine.evaluate(36,bad,test(bits.slice(1))).ok);
          result.shortened++;
        }
        assert.ok(engine.evaluate(36,bad,test([...bits.slice(0,-1),1-bit])).ok);
        result.reversed++;
      } else {
        assert.match(why,/no successful call history/);
        result.unreachable++;
      }
      // For unreachable old states present only the selected final argument
      // at initialization. This negative control is not a graph proof.
      const suite=saved||test([bit]);
      cases.push(JSON.stringify([bad,suite]));
      labels.push(saved?"slot "+slot:"none");
      digest.update(JSON.stringify([edges,at,bit,expected,slot,saved??null])+"\n");
    }
    if ((table+1)%100===0) console.log(table+1,"tables compared");
  }
  writeFileSync(batch,cases.join("\n")+"\n",{flag:"wx"});
  execFileSync("lake",["build","Counterexample"],{timeout:900000,stdio:["ignore","pipe","inherit"],maxBuffer:8<<20});
  const lean=execFileSync("lake",["env","lean","--tstack=65536","-j1","--run","tools/ReadCases.lean",batch],
    {encoding:"utf8",timeout:1200000}).trim().split(/\r?\n/);
  assert.equal(lean.length,labels.length);
  for (const [i,value] of lean.entries()) {
    assert.equal(value,labels[i],"independent reader, case "+i);
    result.lean++;
  }
} finally {
  for(const path of [input,file,batch]) if(existsSync(path))unlinkSync(path);
  rmdirSync(folder);
}
result.sha256=digest.digest("hex");
const out="research/results/replay.json";
if(process.argv.includes("--check")) assert.deepEqual(result,JSON.parse(read(out)));
else writeFileSync(out,JSON.stringify(result,null,2)+"\n");
console.log(JSON.stringify(result));
