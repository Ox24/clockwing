import {readFileSync,writeFileSync,mkdtempSync,unlinkSync,rmdirSync,existsSync} from "node:fs";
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

// Bit assignments follow source order. The layout bit changes only
// comments and whitespace. The entry is always the last definition.
function generate(m) {
  const name=m&16?"readLast":"lastValue";
  const code=[
    "const Padding = "+(m&1?9:8)+";",
    "module Signal {",
    "  fn lift(x:u8) -> u16 { return x + "+(m&2?2:1)+"; }",
    "  export fn last[N in 1..="+(m&8?3:2)+"](xs:[u8;N]) -> u16",
    "    ensures { result <= "+(m&4?400:300)+" }",
    "  { return lift(xs[N-1]); }",
    "}",
    "import Signal.last as "+name+";",
    "fn sample(xs:[u8;2]) -> u16 { return "+name+"[2](xs); }",
    "fn gap(x:u16,y:u16) -> u16 {",
    m&32 ? "  return abs(y-x);" : "  return abs(x-y);",
    "}",
    "fn distance(xs:[u8;2]) -> u16 { return gap(sample(xs),"+(m&64?16:8)+"); }",
    "entry distance "+(m&128?"sporadic 2ms deadline 200us":"every 1ms deadline 150us")+" fallback 0;",
  ];
  return code.join(m&256?"   // same line\r\n \t":"\n")+"\n";
}
function expected(m) {
  if(m&15)return 0;    // The complete module includes all specializations.
  if(m&16)return 3;    // Changed import before sample.
  if(m&32)return 4;    // Changed gap.
  return 5;            // Only the entry or comments changed.
}

const dir=mkdtempSync(join(tmpdir(),"clockwing-groups-"));
const file=join(dir,"trial.cw"), origin=join(dir,"base.cw");
const trace=join(dir,"calls.cwr"), batch=join(dir,"cases.jsonl");
const files=[origin,file,trace,batch];
const raw=(...args)=>execFileSync(cli,args,{maxBuffer:2**21,windowsHide:true,timeout:60000});
const text=(...args)=>raw(...args).toString().replace(/\r\n/g,"\n").trimEnd();
const cases=[], inputs=createHash("sha256"), observations=createHash("sha256");
const stats={pairs:0,assignments:0,equal_images:0,approved_pairs:0,entry_attempts_rejected:0,
  same_guests:0,same_guest_no_reuse:0,distinct_guests:0,distinct_with_reuse:0,
  assigned_histogram:{},calls:0,successful:0,late:0,invalid:0,examples:[]};
const base=generate(0);
const decision=(s,fresh=false)=>{
  const reply=engine.plan([base,s],fresh);
  const plan=compiled.checked(reply).trimEnd();
  assert.equal(plan,text("verify",origin,"--with",file,...(fresh?["--fresh"]:[]),"--plan"));
  const lines=plan.split("\n").slice(2);
  assert.equal(lines.length,reply.metrics[0]);
  const rows=lines.map(r=>r.split("\t"));
  assert.equal(rows.filter(r=>r[5]==="entry").length,2);
  const edits=rows.filter(r=>r[5]==="reuse");
  assert.equal(edits.length,reply.metrics[1]);
  for(const r of edits){
    assert.equal(r[0],"2");
    assert.equal(r[6],"1");
    assert.deepEqual(r.slice(7),edits[0].slice(7));
  }
  return {source:s,tokens:+(edits[0]?.[7]??0),count:+(edits[0]?.[8]??0),
          rows:edits.map(r=>+r[1])};
};
try{
  writeFileSync(origin,base,{flag:"wx"});
  let first;
  for(let m=0;m<512;m++){
    const source=generate(m), wanted=expected(m);
    writeFileSync(file,source);
    const plan=decision(source);
    assert.deepEqual(plan.rows,Array.from({length:wanted},(_,i)=>i));
    assert.deepEqual(decision(source,true).rows,[]);
    cases.push(JSON.stringify(plan));
    inputs.update(cases.at(-1)+"\n");
    stats.assigned_histogram[wanted]=(stats.assigned_histogram[wanted]??0)+1;
    stats.assignments+=wanted;
    stats.approved_pairs+=+(wanted>0);
    const deadline=m&128?200:150;
    const calls=Array.from({length:256},(_,x)=>{
      const valid=+(x%16!==15),late=+(x%16===14);
      return [x,x,valid,0,10,deadline-10+late].join(" ")+" | distance(["+(255-x)+", "+x+"])";
    }).join("\n");
    writeFileSync(trace,calls);
    const {bytes,frames}=compiled.play(engine,source,host,calls);
    const guest=Buffer.from(bytes);
    assert.deepEqual(guest,raw("wasm",file,"profiles/local.host"));
    assert.equal(frames,text("simulate",file,"profiles/local.host",trace,"--frames"));
    const lines=frames.split("\n");
    assert.equal(lines.length,256);
    for(const [x,line] of lines.entries()){
      const row=line.split("\t"), status=x%16===15?1:x%16===14?7:0;
      const result=status?0:Math.abs(x+(m&2?2:1)-(m&64?16:8));
      assert.equal(+row[6],status,"case "+m+" input "+x);
      const out=Buffer.alloc(128);
      out.writeUInt32LE(result);
      assert.equal(row[8],out.toString("hex"));
      stats.calls++;
      if(status===7)stats.late++;
      else if(status===1)stats.invalid++;
      else stats.successful++;
    }
    const path=join(dir,m+".wasm");
    files.push(path);
    writeFileSync(path,guest,{flag:"wx"});
    observations.update(guest).update(frames);
    first??=guest;
    const same=guest.equals(first);
    stats.same_guests+=+same;
    stats.distinct_guests+=+!same;
    stats.same_guest_no_reuse+=+(same&&!wanted);
    stats.distinct_with_reuse+=+(!same&&wanted>0);
    if(!m || !(m&(m-1)))stats.examples.push({mask:m,rows:wanted,guest_equal:same});
    stats.pairs++;
    if(stats.pairs%64===0)console.log(stats.pairs,"source pairs and",stats.calls,"guest calls");
  }
  writeFileSync(batch,cases.join("\n")+"\n",{flag:"wx"});
  execFileSync("lake",["build","Clockwing.GuestSharing","Reuse"],{timeout:900000,
    stdio:["ignore","pipe","inherit"],maxBuffer:8<<20});
  const lean=execFileSync("lake",["env","lean","--tstack=65536","-j1","--run","tools/ReadReuse.lean",dir],
    {encoding:"utf8",timeout:1200000}).trim().split(/\r?\n/);
  assert.equal(lean.length,stats.pairs);
  for(const [m,line] of lean.entries()){
    const [index,count,used,equal]=line.split(" ").map(Number);
    assert.deepEqual([index,count,used],[m,m&8?7:6,expected(m)]);
    assert.ok(used<=equal&&equal<=5);
    stats.equal_images+=equal;
    stats.entry_attempts_rejected++;
    const example=stats.examples.find(x=>x.mask===m);
    if(example)example.equal_images=equal;
  }
}finally{
  for(const f of files)if(existsSync(f))unlinkSync(f);
  rmdirSync(dir);
}
stats.sources_sha256=inputs.digest("hex");
stats.observations_sha256=observations.digest("hex");
const output="research/results/reuse.json";
if(process.argv.includes("--check"))assert.deepEqual(stats,JSON.parse(read(output)));
else writeFileSync(output,JSON.stringify(stats,null,2)+"\n");
console.log(stats.pairs,"pairs,",stats.assignments,"of",stats.equal_images,"equal helpers assigned");
