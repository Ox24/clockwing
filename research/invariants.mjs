// Every binary-input transition function on {0,1,2}, combined with every
// subset containing the initial state 0. Check the mathematical boundary,
// the first reachable violation, replay and the executed guest separately.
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
const host=read("profiles/local.host");
const clauses=["pos == 0","pos != 2","pos != 1","pos <= 2"];
const words=[[0],[1],[0,0],[0,1],[1,0],[1,1]];
const test=bits=>"test path { "+bits.map(b=>"accept hop("+!!b+");").join(" ")+" }";
function source(table,j){
  return `type Node = int[0..=2];
const edges: [Node; 6] = [${table.join(", ")}];
fn hop(bit: bool) -> Node
    ensures { result == after(pos) }
{
    state pos: Node = 0;
    invariant { ${clauses[j]} }
    pos = edges[pos * 2 + if bit { 1 } else { 0 }];
    return pos;
}

entry hop every 1ms deadline 250us fallback 0;
`;
}
const stats={tables:0,programs:0,inductive:0,unreachable:0,refuted:0,first_call:0,
  second_call:0,native:0,lean:0,guest_ok:0,guest_postcondition:0,invalid:0,late:0,
  byte_comparisons:0,per_set:clauses.map(predicate=>({predicate,inductive:0,unreachable:0,refuted:0}))};
const digest=createHash("sha256");
const dir=mkdtempSync(join(tmpdir(),"Clockwing invariants "));
const input=join(dir,"graph.cw"), file=join(dir,"saved.cwt"), batch=join(dir,"cases.jsonl");
const cases=[], labels=[], guests=[];
function run(bytes,edges,allowed) {
  const wasm=new WebAssembly.Module(bytes);
  assert.deepEqual(WebAssembly.Module.imports(wasm),[]);
  const g=new WebAssembly.Instance(wasm).exports;
  let previous=0;
  // Four two-bit prefixes, a fault and a new call after that fault.
  // Distinguish the return value zero from a fault with fallback zero.
  for(let n=0;n<4;n++){
    for(let i=0;i<4;i++){
      const bit=i===0?n>>1:n&1;
      const next=edges[previous*2+bit];
      const invalid=i===2 && n%2===0, late=i===2 && n%2===1;
      // A failed postcondition occurs before the publication time check.
      const status=invalid?1:!allowed(next)?10:late?7:0;
      assert.equal(g.put(0,bit),0);
      assert.equal(g.begin(0,0,+!invalid,0,10),0);
      assert.equal(g.finish(late?241:240),status);
      previous=status===0?next:0;
      assert.equal(g.get(0),previous);
      stats[status===0?"guest_ok":status===10?"guest_postcondition":invalid?"invalid":"late"]++;
    }
    assert.equal(g.begin(0,0,0,0,10),0);
    assert.equal(g.finish(10),1);
    assert.equal(g.get(0),0);
    stats.invalid++;
    previous=0;
  }
}
try {
  for(let table=0;table<729;table++) {
    const edges=Array.from({length:6},(_,k)=>Math.floor(table/(3**k))%3);
    stats.tables++;
    for(let j=0;j<4;j++) {
      const allowed=k=>((2*j+1)>>k&1)===1;
      const row=edges.map((target,k)=>!allowed(k>>1)?"-":allowed(target)?"+":"!").join("");
      const closed=!row.includes("!");
      const witness=words.find(xs=>!allowed(xs.reduce((k,b)=>edges[2*k+b],0)));
      const group=closed?"inductive":witness?"refuted":"unreachable";
      assert.ok(!closed||!witness);
      stats[group]++;
      stats.per_set[j][group]++;
      const src=source(edges,j), answer=engine.evaluate(48,src,"hop");
      assert.equal(answer.ok,closed,src+"\n"+answer.text);
      const [why,saved,extra]=answer.text.split("\0");
      assert.equal(extra,undefined);
      assert.equal(!!saved,!!witness,why);
      let slot="-";
      if(!closed) {
        assert.match(why,/state invariant before commit in hop · slot [0-9]+/);
        if(witness) {
          const bits=Array.from(saved.matchAll(/accept hop\((true|false)\);/g),m=>+(m[1]==="true"));
          assert.deepEqual(bits,witness);
          slot=why.match(/slot ([0-9]+)/)[1];
          const replay=engine.evaluate(36,src,saved);
          assert.equal(replay.ok,false);
          assert.match(replay.text,/Postcondition/);
          stats[bits.length===1?"first_call":"second_call"]++;
        } else assert.match(why,/no successful call history/);
      }
      writeFileSync(input,src);
      const native=spawnSync(cli,["explore",input,"hop","--save-case",file],{encoding:"utf8",timeout:60000});
      assert.equal(native.status,closed?0:1,native.error?.message||native.stderr);
      assert.ok((native.stdout+native.stderr).replaceAll("\r","").includes(why),why);
      assert.equal(existsSync(file),!!witness);
      if(saved) {
        assert.equal(read(file),saved);
        unlinkSync(file);
      }
      stats.native++;
      const encoded=engine.evaluate(9,src,host);
      assert.equal(encoded.ok,true,encoded.text.slice(0,150));
      const data=Buffer.from(encoded.text,"hex");
      run(data,edges,allowed);
      const path=join(dir,stats.programs+".wasm");
      writeFileSync(path,data,{flag:"wx"});
      guests.push(path);
      cases.push(JSON.stringify([src,saved||test([0])]));
      labels.push(row+" "+slot);
      digest.update(src).update(data).update(row+" "+slot+"\n"+(saved||""));
      stats.programs++;
    }
    if(stats.tables%100===0)console.log(stats.tables,"tables compared");
  }
  writeFileSync(batch,cases.join("\n")+"\n",{flag:"wx"});
  execFileSync("lake",["build","Clockwing.Origin","Counterexample","Invariants"],
    {timeout:900000,stdio:["ignore","pipe","inherit"],maxBuffer:8<<20});
  const lean=execFileSync("lake",["env","lean","--tstack=65536","-j1","--run","tools/ReadInvariants.lean",dir],
    {encoding:"utf8",timeout:1200000}).trim().split(/\r?\n/);
  assert.equal(lean.length,labels.length);
  for(const [i,value] of lean.entries()) {
    assert.equal(value,labels[i],"independent reader, case "+i);
    stats.lean++;
    stats.byte_comparisons++;
  }
} finally {
  for(const path of [input,file,batch,...guests]) if(existsSync(path))unlinkSync(path);
  rmdirSync(dir);
}
assert.deepEqual(stats.per_set.map(x=>[x.inductive,x.unreachable,x.refuted]),
  [[81,0,648],[144,45,540],[144,45,540],[729,0,0]]);
assert.equal(stats.first_call,1458);
assert.equal(stats.second_call,270);
stats.sha256=digest.digest("hex");
const out="research/results/invariants.json";
if(process.argv.includes("--check"))assert.deepEqual(stats,JSON.parse(read(out)));
else writeFileSync(out,JSON.stringify(stats,null,2)+"\n");
console.log(JSON.stringify(stats));
