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

// Each pair builds one result using map and the other using indexed
// writes. The oracle below constructs independent typed values and ABI
// images. The editor compiler and native CLI each parse both sources.
const cases = {
  scale: {params:"xs:[i8;N], b:i8",type:"i16",zero:"0",term:"x * b"},
  flags: {params:"xs:[i8;N]",type:"bool",zero:"false",term:"x < 0"},
  pairs: {params:"xs:[i8;N]",type:"[i16;2]",zero:"[0;2]",term:"[x,-x]"},
  points: {pre:"struct Pt { x:i8, y:i8 }",params:"xs:[Pt;N]",type:"Pt",
    zero:"Pt{x:0,y:0}",term:"Pt{x:x.y,y:x.x}"},
  partial: {params:"xs:[i32;N], d:i32",type:"i32?",zero:"none(i32)",term:"checked_div(x,d)"},
  tagged: {pre:"enum Sample { Value(i8), Missing }",params:"xs:[i8;N]",type:"Sample",
    zero:"Sample.Missing",term:"if x==0 {Sample.Missing} else {Sample.Value(x)}"},
  reverse: {params:"xs:[i8;N]",type:"i8",zero:"0",term:"xs[N-3-k]",range:true},
  changes: {params:"xs:[i8;N]",type:"i16",zero:"0",term:"xs[k+2] - prev[k+2]",range:true,
    start:"state prev:[i8;N]=[0;N];",end:"prev=xs;"}
};
function program(key,n,transform){
  const c=cases[key], zero="["+c.zero+";N]";
  const selection=c.range?"k in -2..N-2":"x in xs";
  const iteration=c.range?"k in -2..N-2":"i in 0..N";
  const inside=c.range?"out[k+2]":"let x=xs[i]; out[i]";
  const computation=transform?"let result_row=map "+selection+" { "+c.term+" };":
    "var out="+zero+"; for "+iteration+" { "+inside+"="+c.term+"; } let result_row=out;";
  // Instantiating N here makes the experiment independent of size specialization.
  const source=[c.pre, "fn "+key+"("+c.params+")->["+c.type+";N] {", c.start, computation,
    c.end,"return result_row;", "}", "entry "+key+" deadline 1000us fallback "+zero+";"];
  return source.filter(Boolean).join("\n").replace(/\bN\b/g,String(n))+"\n";
}

const array=(n,body)=>Array.from({length:n},(_,i)=>body(i));
const row=values=>"["+values.join(", ")+"]";
const point=(x,y)=>"Pt { x: "+x+", y: "+y+" }";
function pack(values) {
  const b=Buffer.alloc(128);
  let at=0;
  for (const word of values.flat()) {
    if(typeof word==="boolean")b.writeUInt8(+word,at++);
    else {b.writeInt32LE(word,at); at+=4}
  }
  return b.toString("hex");
}
function examples(key,n,count,inject){
  let seed=n, previous=Array(n).fill(0);
  const draw=()=>((seed=(Math.imul(seed,1664525)+1013904223)>>>0)>>>24)-128;
  return array(count,i=>{
    const mode=inject?i%32:-1, status=mode===7?1:mode===15?7:0;
    const prefix=mode===7?i+" "+i+" 0 0 10 10 | ":mode===15?i+" "+i+" 1 0 10 991 | ":
      mode===23?i+" "+i+" 1 0 10 990 | ":"";
    const xs=array(n,j=>i<2**n?(i>>j&1?-128:127):(i+j)%9===0?0:draw());
    let arg=row(xs), words=xs, values, fields, fallback=Array(n).fill(0);
    switch(key){
      case "scale": {
        const b=draw();
        arg+=", "+b; words=xs.concat(b); values=xs.map(x=>x*b);
        break;
      }
      case "flags": values=xs.map(x=>x<0);break;
      case "pairs": {
        fields=xs.map(x=>[x,-x]);
        values=fields.map(row);
        break;
      }
      case "points": {
        words=xs.map(x=>[x,draw()]);
        arg=row(words.map(([x,y])=>point(x,y)));
        fields=words.map(([x,y])=>[y,x]);
        values=fields.map(([x,y])=>point(x,y));
        break;
      }
      case "partial": {
        const d=[-1,0,1,-2,3,2147483647,-2147483648,draw()][i%8];
        if(i%4===0)xs[0]=-2147483648;
        if(i%4===2)xs[0]=2147483647;
        arg=row(xs)+", "+d; words=xs.concat(d);
        fields=xs.map(x=>!d||(x===-2147483648&&d===-1)?[false,0]:[true,Math.trunc(x/d)]);
        values=fields.map(([ok,x])=>ok?"some("+x+")":"none");
        break;
      }
      case "tagged": {
        fields=xs.map(x=>[x===0?1:0,x]);
        values=xs.map(x=>x===0?"Sample.Missing":"Sample.Value("+x+")");
        fallback=Array(n).fill([1,0]);
        break;
      }
      case "reverse": values=xs.slice().reverse();break;
      case "changes": {
        values=xs.map((x,j)=>x-previous[j]);
        previous=status?Array(n).fill(0):xs;
        break;
      }
      default: throw Error(key);
    }
    return {prefix,call:key+"("+arg+")",answer:row(values),status,
      input:pack(words),output:pack(status?fallback:(fields??values))};
  });
}

const report={pairs:0,programs:0,identical_guests:0,functional_calls:0,timed_calls:0,faults:0,rows:[]};
const sources=createHash("sha256"), observations=createHash("sha256");
const dir=mkdtempSync(join(tmpdir(),"clockwing-maps-"));
const file=join(dir,"trial.cw"), trace=join(dir,"trial.cwr");
const raw=(...args)=>execFileSync(cli,args,{maxBuffer:2**21,windowsHide:true,timeout:60000});
const text=(...args)=>raw(...args).toString().replace(/\r\n/g,"\n").trimEnd();
const digest=data=>createHash("sha256").update(data).digest("hex");
function check(key,n,transform,plain,timed) {
  const source=program(key,n,transform);
  sources.update(source);
  writeFileSync(file,source);
  const rows=compiled.checked(engine.evaluate(47,source));
  assert.equal(rows,text("inspect",file,"--rows"));
  const [,,,cost,cells,inputs,outputs]=rows.split("\t").map(Number);
  const timing=engine.evaluate(0,source,host);
  compiled.checked(timing);
  const time=timing.metrics[7];
  assert.equal(time,30+2*cost);
  const deadline=t=>source.replace("1000us",t+"us");
  assert.ok(engine.evaluate(0,deadline(time),host).ok);
  const late=engine.evaluate(0,deadline(time-1),host);
  assert(!late.ok && /deadline/.test(late.text));
  // eval invokes both the source interpreter and the lowered program.
  const calls=plain.map(t=>t.call), wanted=plain.map(t=>t.answer).join("\n");
  assert.equal(text("eval",file,...calls),wanted);
  assert.equal(compiled.checked(engine.evaluate(31,source,calls.join("\n"))),wanted);
  report.functional_calls+=plain.length;
  const lines=timed.map(t=>t.prefix+t.call).join("\n");
  writeFileSync(trace,lines);
  const {bytes,frames}=compiled.play(engine,source,host,lines);
  assert.deepEqual(Buffer.from(bytes),raw("wasm",file,"profiles/local.host"));
  assert.equal(frames,text("simulate",file,"profiles/local.host",trace,"--frames"));
  const replies=frames.split("\n");
  assert.equal(replies.length,timed.length);
  for(const [i,t] of timed.entries()){
    const row=replies[i].split("\t");
    assert.equal(+row[6],t.status,key+" status "+i);
    assert.equal(row[7],t.input,key+" input "+i);
    assert.equal(row[8],t.output,key+" output "+i);
    report.timed_calls++;
    if(t.status)report.faults++;
  }
  observations.update(wanted+"\n"+frames+"\n");
  report.programs++;
  return {bytes,frames,usage:{cost,cells,inputs,outputs,response_us:time}};
}

try{
  for(const key of Object.keys(cases)){
    for(let n=1;n<=4;n++){
      const plain=examples(key,n,128,false),timed=examples(key,n,512,true);
      const mapped=check(key,n,true,plain,timed), loop=check(key,n,false,plain,timed);
      assert.equal(mapped.frames,loop.frames);
      const same=Buffer.from(mapped.bytes).equals(Buffer.from(loop.bytes));
      if(same)report.identical_guests++;
      report.rows.push({key,n,map:mapped.usage,loop:loop.usage,
        map_sha256:digest(mapped.bytes),loop_sha256:digest(loop.bytes)});
      report.pairs++;
    }
    console.log(key,"agrees at all four sizes");
  }
  report.sources_sha256=sources.digest("hex");
  report.observations_sha256=observations.digest("hex");
  const path="research/results/maps.json";
  if(process.argv.includes("--check"))assert.deepEqual(report,JSON.parse(read(path)));
  else writeFileSync(path,JSON.stringify(report,null,2)+"\n");
  console.log(report.pairs,"pairs,",report.identical_guests,"identical binaries,",
    report.functional_calls,"functional calls,",report.timed_calls,"timed calls,",report.faults,"faults");
}finally{
  for(const name of [file,trace]){
    try{unlinkSync(name)}catch(error){if(error.code!=="ENOENT")throw error}
  }
  rmdirSync(dir);
}
