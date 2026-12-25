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

// For every row, compare a folded and an imperative source against an
// independent answer, the native CLI, the web compiler and the guest.
// The Lean reader generates fresh images and encodings at the end.
const array=(n,body)=>Array.from({length:n},(_,i)=>body(i));
const row=values=>"["+values.join(", ")+"]";
function pack(values) {
  const b=Buffer.alloc(128);
  let at=0;
  for (const word of values.flat()) {
    if(typeof word==="boolean")b.writeUInt8(+word,at++);
    else {b.writeInt32LE(word,at); at+=4}
  }
  return b.toString("hex");
}

const dir=mkdtempSync(join(tmpdir(),"clockwing-folds-"));
const file=join(dir,"trial.cw"), trace=join(dir,"trial.cwr");
const raw=(...args)=>execFileSync(cli,args,{stdio:["ignore","pipe","pipe"],maxBuffer:2**23,windowsHide:true,timeout:120000});
const text=(...args)=>raw(...args).toString().replace(/\r\n/g,"\n").trimEnd();
const digest=data=>createHash("sha256").update(data).digest("hex");
const observations=createHash("sha256");
const stats={pairs:0,programs:0,same_guest:0,successful:0,assertions:0,late:0,rows:[]};
const trials=[];
const app=name=>read("projects/fold/"+name+".cw").replace(/\r\n/g,"\n");
const cheapest=app("cheapest"), decimal=app("decimal"), advance=app("advance");
const bounds=`type Edge=int[-2..=2];
fn bounds(a:Edge,b:Edge)->i32 {
    return fold i in a..b with z:i32=7 {3*z+i};
}
entry bounds deadline 250us fallback 0;
`;
const guarded=`type Item=int[-1..=1];
fn take(x:Item)->Item requires {x>=0} {return x;}
fn guarded(xs:[Item;4], n:int[0..=4])->i32 {
    return fold i in 0..n with z:i32=0 {z+take(xs[i])};
}
entry guarded deadline 250us fallback 0;
`;

const programs=[
  [decimal,decimal.replace(/return fold d.*;/,
    "var value:int[0..=9999]=0; for d in digits {value=10*value+d;} return value;"),
    array(10000,n=>{
      const ds=String(n).padStart(4,"0").split("").map(Number);
      return ["decimal("+row(ds)+")",ds,String(n),[n]];
    })],
  [cheapest,cheapest.replace(/return fold i[^]*?\n    };/,`var best:Pick?=none(Pick);
    for i in 0..count {
        best = match best {
            none => some(Pick {at:i, cost:costs[i]}),
            some(p) => if costs[i] < p.cost {some(Pick {at:i,cost:costs[i]})} else {best},
        };
    }
    return best;`),
    array(5**5,n=>{
      const xs=array(4,j=>[-128,-1,0,1,127][Math.floor(n/5**j)%5]);
      const count=Math.floor(n/625);
      const best=Math.min(...xs.slice(0,count)), at=xs.indexOf(best);
      const answer=count?`some(Pick { at: ${at}, cost: ${best} })`:"none";
      return ["cheapest("+row(xs)+", "+count+")",[...xs,count],answer,count?[true,at,best]:[false,0,0]];
    })],
  [advance,advance.replace(/return fold i.*;/,
    "var position:u16=origin; for i in 0..128 {position+=1;} return position;"),
    array(256,n=>["advance("+n+")",[n],String(n+128),[n+128]])],
  [bounds,bounds.replace(/return fold i.*;/,
    "var z:i32=7; for i in a..b {z=3*z+i;} return z;"),
    array(25,n=>{
      const a=n%5-2,b=Math.floor(n/5)-2;
      let y=7;
      for(let i=a;i<b;i++)y=y*3+i;
      return [`bounds(${a}, ${b})`,[a,b],String(y),[y]];
    })],
  [guarded,guarded.replace(/return fold i.*;/,
    "var z:i32=0; for i in 0..n {z+=take(xs[i]);} return z;"),
    array(3**4*5,n=>{
      const xs=array(4,j=>Math.floor(n/3**j)%3-1), count=Math.floor(n/81);
      const prefix=xs.slice(0,count), sum=prefix.filter(x=>x===1).length;
      return ["guarded("+row(xs)+", "+count+")",[...xs,count],
        prefix.includes(-1)?null:String(sum),[sum]];
    })]
];

const invalid=[
  "fn f()->u8{return fold i in 0..2 with x:u8=-1 {0};}",
  "fn f()->i32{return fold i in 0..2 with x:u8=0 {if i==0 {256} else {0}};}",
  "fn f(n:int[0..=2])->u8{return fold i in n..n with x:u8=0 {x+256};}",
  "fn f()->i8{return fold i in 0..2 with i:i8=0 {i};}",
  "fn f()->i8{return fold i in 0..2 with z:i8=i {z};}",
  "fn f()->i8{return fold i in 0..2 with z:i8=0 {true};}",
  "fn f()->i8{return fold i in 0..2 with z=0 {0};}",
  "fn f()->i8{return fold i in 0..2 with z:i8=0 {0}+z;}",
  "fn f()->i32{return fold i in 0..2 with z:i32=2147483647 {z+1};}",
  "fn f()->i8{return fold i in 0..129 with z:i8=0 {0};}",
  "fn f()->i8{return fold i in 0..0 with z:i8=0 {0};}",
  "fn f()->i8{return fold i in 3 with z:i8=0 {0};}",
  "enum A{X,Y} enum B{X,Y} fn f()->A{return fold i in 0..2 with z:A=A.X {B.Y};}"
];

function exercise(source, samples) {
  writeFileSync(file,source);
  const rows=compiled.checked(engine.evaluate(47,source));
  assert.equal(rows,text("inspect",file,"--rows"));
  const [,name,,cost]=rows.trimEnd().split("\n").at(-1).split("\t");
  const time=30+2*Number(cost);
  const withDeadline=n=>source.replace(/deadline \d+us/,"deadline "+n+"us");
  const tight=withDeadline(time),late=withDeadline(time-1);
  const accepted=engine.evaluate(0,tight,host);
  assert(accepted.ok,accepted.text);
  assert.equal(accepted.metrics[7],time);
  const refused=engine.evaluate(0,late,host);
  assert(!refused.ok && /deadline/.test(refused.text));
  writeFileSync(file,tight);
  assert.match(text("check",file,"profiles/local.host"),/0 us local slack/);
  writeFileSync(file,late);
  assert.throws(()=>text("check",file,"profiles/local.host"),e=>e.status===1 &&
    /response exceeds deadline/.test(e.stdout+" "+e.stderr));
  writeFileSync(file,source);
  const bytes=raw("wasm",file,"profiles/local.host");
  writeFileSync(join(dir,trials.length+".wasm"),bytes);
  trials.push({source,tight,late});
  const valid=samples.filter(t=>t[2]!==null);
  for(let i=0;i<valid.length;i+=100){
    const group=valid.slice(i,i+100), calls=group.map(t=>t[0]);
    const wanted=group.map(t=>t[2]).join("\n");
    assert.equal(text("eval",file,...calls),wanted);
    assert.equal(compiled.checked(engine.evaluate(31,source,calls.join("\n"))),wanted);
    stats.successful+=group.length;
  }
  const timed=samples.map(([call,input,answer,out])=>[call,input,answer===null?5:0,out]);
  const [call,input,,out]=valid[0];
  const limit=Number(source.match(/deadline (\d+)us/)[1]);
  timed.push(["0 0 1 0 10 "+(limit-10)+" | "+call,input,0,out]);
  timed.push(["1 1 1 0 10 "+(limit-9)+" | "+call,input,7,out]);
  const history=createHash("sha256");
  for(let i=0;i<timed.length;i+=200){
    const group=timed.slice(i,i+200);
    const lines=group.map(t=>t[0]).join("\n");
    writeFileSync(trace,lines);
    const result=compiled.play(engine,source,host,lines);
    assert.deepEqual(Buffer.from(result.bytes),bytes);
    assert.equal(result.frames,text("simulate",file,"profiles/local.host",trace,"--frames"));
    const replies=result.frames.split("\n");
    assert.equal(replies.length,group.length);
    for(const [j,t] of group.entries()){
      const r=replies[j].split("\t");
      assert.equal(+r[6],t[2],t[0]);
      assert.equal(r[7],pack(t[1]),"input "+t[0]);
      assert.equal(r[8],pack(t[2]?[]:t[3]),"output "+t[0]);
      if(t[2]===5) stats.assertions++;
      if(t[2]===7) stats.late++;
    }
    history.update(result.frames+"\n");
    observations.update(result.frames+"\n");
  }
  stats.programs++;
  return {name,slots:Number(cost),response_us:time,bytes:bytes.length,
    sha256:digest(bytes),frames:history.digest("hex")};
}

try{
  for(const [left,right,samples] of programs){
    assert.notEqual(left,right);
    const fold=exercise(left,samples), loop=exercise(right,samples);
    assert.equal(fold.frames,loop.frames);
    if(fold.sha256===loop.sha256)stats.same_guest++;
    stats.pairs++;
    stats.rows.push({name:fold.name,cases:samples.length,fold,loop});
    console.log(fold.name,samples.length,fold.slots,loop.slots,fold.response_us,fold.bytes);
  }
  for(const source of invalid){
    writeFileSync(file,source);
    assert.throws(()=>text("check",file),e=>e.status===1,source);
    assert(!engine.evaluate(47,source).ok,source);
  }
  writeFileSync(join(dir,"cases.jsonl"),trials.map(t=>JSON.stringify(t)).join("\n")+"\n");
  writeFileSync(join(dir,"bad.json"),JSON.stringify(invalid));
  execFileSync("lake",["build","Clockwing.GuestSharing"],{timeout:900000,
    stdio:["ignore","pipe","inherit"],maxBuffer:8<<20});
  const lean=execFileSync("lake",["env","lean","--tstack=65536","-j1","--run","tools/ReadFolds.lean",dir],
    {encoding:"utf8",timeout:1200000}).trim();
  assert.equal(lean,trials.length+" "+invalid.length);
  stats.lean_guests=trials.length;
  stats.refused_sources=invalid.length;
  stats.frames_sha256=observations.digest("hex");
  stats.sources_sha256=digest(JSON.stringify([trials,invalid]));
  const dst="research/results/folds.json";
  if(process.argv.includes("--check"))assert.deepEqual(stats,JSON.parse(read(dst)));
  else writeFileSync(dst,JSON.stringify(stats,null,2)+"\n");
  console.log(stats.pairs,"pairs",stats.same_guest,"identical binaries",stats.successful,
    "valid calls",stats.assertions,"assertions",stats.late,"late");
}finally{
  for(const name of [file,trace,join(dir,"cases.jsonl"),join(dir,"bad.json"),
    ...trials.map((_,i)=>join(dir,i+".wasm"))]){
    try{unlinkSync(name)}catch(error){if(error.code!=="ENOENT")throw error}
  }
  rmdirSync(dir);
}
