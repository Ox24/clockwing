// Compare source-level choices, their wire layout and the actual guest.
// The reference below uses the declared encoding, never compiler offsets.
import {readFileSync,writeFileSync,mkdtempSync,unlinkSync,rmdirSync} from "node:fs";
import {resolve,join} from "node:path";
import {tmpdir} from "node:os";
import {createHash} from "node:crypto";
import {execFileSync} from "node:child_process";
import assert from "node:assert/strict";
import {loadEngine} from "../site/engine.js";
import compiled from "../site/run.js";
const kit=process.argv.includes("--kit"), read=file=>readFileSync(file,"utf8");
const config=kit? JSON.parse(read("workbench/engine.js").split(";\n",1)[0].slice("window.clockwingOffline=".length))
   : {wasm:readFileSync("site/compiler.wasm").toString("base64"),examples:[]};
const engine=await loadEngine(config);
const cli=resolve(kit?".":"target/release",process.platform==="win32"?"clockwing.exe":"clockwing");
const host=read("profiles/local.host");
// The index of a case in its declaration determines the tag and the
// order of its fields on the wire. Permute it independently of dispatch.
const labels=["Flag","Pair","Blank"];
const orders=labels.flatMap(a=>labels.filter(b=>b!==a).map(b=>[a,b,labels.find(c=>c!==a&&c!==b)]));
const decl={Flag:"Flag(bool?)",Pair:"Pair([bool; 2])",Blank:"Blank"};
const arms={
  Flag:"Word.Flag(b) => Word.Flag(match b { none => none(bool), some(bit) => some(bit), }),",
  Pair:"Word.Pair(p) => Word.Pair([p[0], p[1]]),",
  Blank:"Word.Blank => Word.Blank,"
};
function program(layout,dispatch,weak) {
  const predicate=weak?"kind(result) == kind(input_word)":"result == input_word";
  return "enum Word { "+layout.map(tag=>decl[tag]).join(", ")+" }\n"+
    "fn kind(item: Word?) -> u8 {\n"+
    "    return match item {\n"+
    "        none => 0,\n"+
    "        some(x) => match x { Word.Blank => 1, Word.Pair(p) => 2, Word.Flag(f) => 3, },\n"+
    "    };\n"+
    "}\n\n"+
    "fn rebuild(input_word: Word?) -> Word?\n"+
    "    ensures { "+predicate+" }\n"+
    "{\n"+
    "    return match input_word {\n"+
    "        none => none(Word),\n"+
    "        some(x) => some(match x {\n"+
    dispatch.map(tag=>"            "+arms[tag]+"\n").join("")+
    "        }),\n"+
    "    };\n"+
    "}\n"+
    "entry rebuild deadline 1ms fallback none(Word);\n";
}

// An optional Word has six fields. The outer and inner presence flags
// contribute independently to the choice of visible data.
function representations(layout) {
  const values=[];
  for(let tag=0;tag<3;tag++) for(let i=0;i<32;i++) {
    const bits=Array.from({length:5},(_,k)=>(i>>k)&1);
    const fields=[bits[0],tag,...bits.slice(1)];
    const kind=bits[0]?layout[tag]:"Absent";
    const canonical=[bits[0],bits[0]?tag:0,0,0,0,0];
    let value=kind;
    if(kind==="Flag" || kind==="Pair") {
      const first=layout.find(x=>x!=="Blank");
      const at=kind===first?2:4;
      const a=fields[at], b=fields[at+1];
      canonical[at]=a;
      if(kind==="Pair" || a)canonical[at+1]=b;
      value+=kind==="Pair"?a+":"+b:a?"("+b+")":"()";
    }
    values.push({fields,canonical,kind,value});
  }
  assert.equal(new Set(values.map(x=>x.value)).size,9);
  return values;
}
function encode(fields) {
  const buf=Buffer.alloc(128);
  buf[0]=fields[0];
  buf.writeInt32LE(fields[1],1);
  buf.set(fields.slice(2),5);
  return buf;
}
function invoke(guest,input,status,output) {
  for(let i=0;i<128;i++)assert.equal(guest.put(i,input[i]),0);
  assert.equal(guest.begin(0,0,1,0,10),0);
  assert.equal(guest.finish(10),status,input.toString("hex"));
  for(let i=0;i<128;i++)assert.equal(guest.get(i),output[i]);
}
const dir=mkdtempSync(join(tmpdir(),"clockwing-variants-"));
const file=join(dir,"trial.cw");
const exec=(...args)=>execFileSync(cli,args,{timeout:60000,maxBuffer:2**21});
const text=(...args)=>exec("contract",file,...args).toString().replace(/\r\n/g,"\n").trimEnd();
const samples=[];
const sources=createHash("sha256"), observations=createHash("sha256"), modules=createHash("sha256");
function compare(layout,dispatch,weak) {
  const source=program(layout,dispatch,weak);
  sources.update(source);
  writeFileSync(file,source);
  const run=(mode,ctx="")=>compiled.checked(engine.evaluate(mode,source,ctx)).trimEnd();
  const {bytes,module}=compiled.direct(engine,source,host);
  assert.deepEqual(Buffer.from(bytes),exec("wasm",file,"profiles/local.host"));
  modules.update(bytes);
  const guest=new WebAssembly.Instance(module).exports;
  const inputs=representations(layout);
  const replies=new Map(inputs.map(x=>[x.fields.toString(),x]));
  const fallback=Buffer.alloc(128);
  let allowed=0,invalid=0,unchanged=0;
  let determined=true,packed=true;
  const classes=new Map();
  for(const x of inputs) {
    const input=encode(x.fields), output=encode(x.canonical);
    invoke(guest,input,0,output);
    if(input.equals(output))unchanged++;
    const key=x.value;
    if(classes.has(key))assert.deepEqual(classes.get(key),output);
    else classes.set(key,output);
    // Mutate one field at a time, even under an inactive parent tag.
    for(let i=0;i<6;i++)for(const bad of i===1?[-1,3]:[2,255]) {
      const damaged=x.fields.slice();
      damaged[i]=bad;
      invoke(guest,encode(damaged),3,fallback);
      invalid++;
    }
    const ctx=x.fields.join(","), table=run(30,ctx);
    if(x===inputs[0] || x===inputs.at(-1))assert.equal(text("--case",ctx),table);
    const [head,...rows]=table.split("\n");
    assert.equal(head.split("\t").length,7);
    assert.equal(rows.length,96);
    const unseen=new Set(replies.keys());
    for(const row of rows) {
      const [status,...parts]=row.split("\t");
      const fields=parts.join(",");
      assert(unseen.delete(fields));
      const y=replies.get(fields);
      const same=fields===x.canonical.toString();
      const permit=weak?x.kind===y.kind:x.value===y.value;
      assert(status.startsWith(same?"program":permit?"permitted":"excluded at line "),ctx+" -> "+row);
      observations.update(ctx+"|"+fields+"|"+status+"\n");
      if(!permit)continue;
      determined&&=x.value===y.value;
      packed&&=same;
      allowed++;
    }
    assert.equal(unseen.size,0);
  }
  assert.equal(invalid,1152);
  assert.equal(unchanged,9);
  assert.equal(determined,!weak);
  assert.equal(packed,false);
  assert.equal(allowed,weak?3072:2720);
  for(const [mode,args,decision] of [[28,[],determined],[43,["--packed"],packed]]) {
    const enumeration=run(mode);
    assert.equal(enumeration,text(...args,"--finite"));
    const prefix=decision?"The contract determines":"The contract allows different";
    assert(enumeration.startsWith(prefix));
    assert(text(...args).startsWith(prefix));
  }
  samples.push({layout:layout.join(","),dispatch:dispatch.join(","),contract:weak?"kind":"value",
    contexts:inputs.length,unchanged,invalid,rows:inputs.length*replies.size,allowed,determined,packed});
}
try {
  for(const layout of orders) {
    for(const dispatch of orders)for(const weak of [false,true])compare(layout,dispatch,weak);
    console.log("Checked",layout.join(","),"in all six match orders with both contracts.");
  }
} finally {
  unlinkSync(file);
  rmdirSync(dir);
}
const total=k=>samples.reduce((sum,row)=>sum+Number(row[k]),0);
const result={programs:samples.length,decisions:2*samples.length,
  contexts:total("contexts"),changed:total("contexts")-total("unchanged"),
  invalid:total("invalid"),rows:total("rows"),allowed:total("allowed"),
  determined:total("determined"),packed:total("packed"),
  sources:sources.digest("hex"),modules:modules.digest("hex"),
  observations:observations.digest("hex"),samples};
const path="research/results/variants.json";
if(process.argv.includes("--check"))assert.deepEqual(result,JSON.parse(read(path)));
else writeFileSync(path,JSON.stringify(result,null,2)+"\n");
console.log(result.programs,"programs,",result.rows,"assignments,",result.contexts,"valid and",
  result.invalid,"corrupted guest calls checked.");
