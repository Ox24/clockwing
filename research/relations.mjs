// Run the actual browser checker without a network or a DOM. Python supplies
// the variants and compares each complete table with its own truth model.
import { readFileSync } from "node:fs";
import { createRequire } from "node:module";
import assert from "node:assert/strict";

const kit = process.argv.includes("--kit");
globalThis.window = {};
const require = createRequire(import.meta.url);
const {loadEngine} = require(kit ? "../workbench/engine.js" : "../site/engine.js");
const data = kit ? window.clockwingOffline : {
  wasm:readFileSync("site/compiler.wasm").toString("base64"), examples:[]
};
const {evaluate} = await loadEngine(data);

function checked(mode, source, values = "") {
  const result = evaluate(mode, source, values);
  assert.equal(result.ok, true, result.text);
  return result.text.trimEnd();
}

const variants = JSON.parse(readFileSync(0, "utf8"));
const answers = variants.map(source => {
  const tables = [];
  for (let temp = -40; temp <= 125; ++temp) {
    for (const old of [0,1]) {
      tables.push(checked(30, source, temp + "," + old));
    }
  }
  return {tables, outputs:checked(28, source), state:checked(29, source)};
});
process.stdout.write(JSON.stringify(answers));
