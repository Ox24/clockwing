// Optional validation with VS Code's tokenizer and Oniguruma engine.
// See editors/README.md for the two pinned development dependencies.
"use strict";
const fs = require("node:fs");
const path = require("node:path");
const assert = require("node:assert/strict");
const tm = require("vscode-textmate");
const oni = require("vscode-oniguruma");
const dir = path.join(__dirname, "..", "editors", "vscode");
const pkg = require(path.join(dir, "package.json"));

async function main() {
  const wasm = fs.readFileSync(require.resolve("vscode-oniguruma/release/onig.wasm"));
  await oni.loadWASM(wasm.buffer.slice(wasm.byteOffset, wasm.byteOffset + wasm.byteLength));
  const registry = new tm.Registry({
    onigLib:Promise.resolve(oni),
    loadGrammar: async (name) => {
      const row = pkg.contributes.grammars.find(x => x.scopeName===name);
      const file = path.join(dir, row.path);
      return tm.parseRawGrammar(fs.readFileSync(file,"utf8"), file);
    }
  });
  const get = async name=>registry.loadGrammar("source.clockwing"+name);
  const grammar=await get(""), project=await get("-project");
  assert(pkg.contributes.languages[0].extensions.includes(".cwr"));
  const snippets=require(path.join(dir,"snippets.json"));
  const defaults=prefix=>{
    const body=Object.values(snippets).find(s=>s.prefix===prefix).body;
    const values={};
    const expand=x=>x.replace(/\$(\d+)/g,(_,n)=>values[n]);
    const raw=Array.isArray(body)?body.join("\n"):body;
    return expand(raw.replace(/\$\{(\d+):([^}]+)\}/g,(_,n,x)=>values[n]=expand(x)));
  };
  assert.equal(defaults("restart"),"let token = step collect(byte) restart if first;");
  assert.equal(defaults("invariant"),"invariant { active != 2 }");
  assert.equal(defaults("enum"),"enum Message { Data(u16), Empty }");
  assert.equal(defaults("matchenum"),"match message {\n\tMessage.Data(value) => value,\n\tMessage.Empty => 0,\n}");
  assert.equal(defaults("module"),"module Bits {\n\texport fn invert(x: bool) -> bool {\n\t\treturn !x;\n\t}\n}");
  assert.equal(defaults("import"),"import Bits.invert as flip;");
  assert.equal(defaults("fold"),"fold x in xs with total: i32 = 0 { total + x }");
  assert.equal(defaults("map"),"map x in xs { x + 1 }");
  assert.equal(defaults("accept"),"accept identity(3);");
  const entries = [
    [grammar,"module Bits {",["module","keyword.other.module"],["Bits","entity.name.type"]],
    [grammar,"import Bits.invert as flip;",["import","keyword.other.module"],["as","keyword.other.module"]],
    [grammar,"export fn invert(x: bool) -> bool {",["export","keyword.other.module"],["invert","entity.name.function"]],
    [grammar,"return module(x);",["module","entity.name.function"]],
    [grammar,"accept encode(16384);",["accept","keyword.other.contract"],["encode","entity.name.function"]],
    [grammar,"return map x in xs { x + 1 };",["map","keyword.control.fold"],["in","keyword.control"]],
    [grammar,"return fold x in xs with total:i32=0 {total+x};",["fold","keyword.control.fold"],["with","keyword.control"]],
    [grammar,"return fold(with);",["fold","entity.name.function"]],
    [grammar,"return map(x);",["map","entity.name.function"]],
    [grammar,"enum Reply { Need(Amount), Full }",["enum","storage.type"],["Reply","entity.name.type"]],
    [grammar,"Reply.Need(n) => { return n; },",["Need","entity.name.type"],["=>","keyword.operator"]],
    [grammar,"2 2 1 0 10 150 | motion(Point {x: 3, y: 1})",["motion","entity.name.function"]],
    [grammar,"fn mean[N in 1..=4](xs: [i16; N]) -> i16 {",["mean","entity.name.function"],["in","keyword.control"]],
    [grammar,"return mean[4](xs);",["mean","entity.name.function"]],
    [grammar,"fn integrate(x: i16, y: u8?) -> i32 {",["integrate","entity.name.function"],["i16","storage.type.numeric"],["?","keyword.operator"]],
    [grammar,"    while n > 0 limit 8 { // return",["while","keyword.control"],["// return","comment.line.double-slash"]],
    [grammar,"match old { some(id) => { return id; }, none => {} }",["match","keyword.control"],["=>","keyword.operator"],["return","keyword.control"]],
    [grammar,"if x==0 {break;} else {continue;}",["break","keyword.control"],["continue","keyword.control"]],
    [grammar,"assert all i in 0..4 { xs[i] > 0 };",["all","keyword.control.fold"]],
    [grammar,"return sum(x, y);",["sum","entity.name.function"]],
    [grammar,"entry process sporadic 5ms deadline 200us fallback 0;",["sporadic","keyword.other.activation"],["200us","constant.numeric.duration"]],
    [grammar,"expect receive(Event.Data, 1) == Status.Gap;",["expect","keyword.other.contract"],["Status","entity.name.type"]],
    [project,"source storage.cw # deterministic",["source","keyword.other"],["storage.cw","string.unquoted"]],
    [grammar,"let part = step parse(x) restart if first;",["restart","keyword.control"]],
    [grammar,"return restart(x);",["restart","entity.name.function"]],
    [grammar,"invariant { active != 2 }",["invariant","keyword.other.contract"]],
    [grammar,"return invariant(x);",["invariant","entity.name.function"]],
    [grammar,"fn lag(x: u8) -> u8 history N",["history","keyword.other.contract"]],
    [grammar,"return history(x);",["history","entity.name.function"]],
    [project,"mixed 1000",["mixed","keyword.other"],["1000","constant.numeric"]],
    [project,"fifo 1000",["fifo","keyword.other"],["1000","constant.numeric"]]
  ];
  for (const [g,text,...expected] of entries){
    const tokens = g.tokenizeLine(text,tm.INITIAL).tokens;
    for (const [word,scope] of expected) {
      assert(tokens.some(t=>text.slice(t.startIndex,t.endIndex)===word && t.scopes.includes(scope+".clockwing")),
        JSON.stringify({text,word,tokens}));
    }
  }
  const sources=["programs","projects/mailbox","events","systems","examples","blocks","timed"];
  let count=0;
  for (const folder of sources) {
    for (const file of fs.readdirSync(folder)) {
      if(!/\.cw[tpsr]?$/.test(file))continue;
      const lang=/\.cw[ps]$/.test(file)?project:grammar;
      for(const row of fs.readFileSync(path.join(folder,file),"utf8").split(/\r?\n/)){
        const result=lang.tokenizeLine(row,tm.INITIAL,200);
        assert(!result.stoppedEarly && result.ruleStack.depth===1,file+" "+row);
      }
      count++;
    }
  }
  registry.dispose();
  console.log("Matched syntax scopes and tokenized",count,"source, project, system and test files.");
}
main().catch(e=>{ console.error(e);process.exitCode=1; });
