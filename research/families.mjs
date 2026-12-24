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
// Compare explicit fixed-size programs with one definition per family.
// The size is baked into types, bounds, initializers and nested calls.
// Build both spellings directly. Neither one reads the other's output.
const workloads=["dot","center","find","prefix","delta"];
function program(kind,n,sized){
  const k=sized?"N":String(n), binder=sized?"[N in 1..=8]":"";
  const arg=sized?"[N]":"", entry=sized?"["+n+"]":"";
  const row="[i8; "+k+"]", vector="[i16; "+k+"]", two="x: "+row+", y: "+row;
  const ys="[0; "+n+"]";
  const unit=(name,signature,result,body)=>
    "fn "+name+binder+"("+signature+") -> "+result+" {\n    "+body.join("\n    ")+"\n}\n";
  const main=(signature,result,body,fallback)=>unit(kind,signature,result,body)+
    "entry "+kind+entry+" deadline 1000us fallback "+fallback+";\n";
  switch(kind) {
    case "dot":
      return main(two,"i32",[
        "var total = 0;",
        "for i in 0.."+k+" { total += x[i] * y[i]; }",
        "return total;"
      ],0);
    case "center":
      return unit("average","xs: "+row,"i8",["return (sum x in xs { x }) / "+k+";"])+
        main("xs: "+row,vector,[
          "let bias = average"+arg+"(xs);",
          "var out = [0; "+k+"];",
          "for i in 0.."+k+" { out[i] = xs[i] - bias; }",
          "return out;"
        ],ys);
    case "find":
      return main("xs: "+row+", key: i8","u8?",[
        "for i in 0.."+k+" { if xs[i] == key { return some(i); } }",
        "return none(u8);"
      ],"none(u8)");
    case "prefix":
      return main("xs: "+row+", used: int[0..="+k+"]","i32",[
        "var total = 0;",
        "for i in 0..used { total += xs[i]; }",
        "return total;"
      ],0);
    case "delta":
      return unit("previous","x: "+row,row,[
          "state old: "+row+" = ["+k+"; "+k+"];",
          "let last = old; old = x; return last;"
        ])+main(two,vector,[
          "let a = step previous"+arg+"(x);",
          "let b = step previous"+arg+"(y);",
          "var out = [0; "+k+"];",
          "for i in 0.."+k+" { out[i] = (x[i] - a[i]) - (y[i] - b[i]); }",
          "return out;"
        ],ys);
    default: throw Error(kind);
  }
}
function image(words){
  const b=Buffer.alloc(128);
  words.forEach((v,i)=>b.writeInt32LE(v,4*i));
  return b;
}
function cases(kind,n) {
  const tests=[];
  // Deterministic signed byte samples, forced ties and integer endpoints.
  let s=n;
  function sample() {
    s=(Math.imul(s,1664525)+1013904223)>>>0;
    return (s>>>24)-128;
  }
  let history=Array(n).fill(0);
  for(let i=0;i<256;i++){
    const x=Array.from({length:n},sample), y=Array.from({length:n},sample);
    if(i%11===0)x.fill(i%2?-128:127);
    const key=i%3?x[i%n]:sample(), used=i%(n+1);
    const status=i%64===24?1:i%64===55?7:0;
    let input=x,output=Buffer.alloc(128);
    switch(kind) {
      case "dot":
        input=x.concat(y);
        output=image([x.reduce((sum,v,j)=>sum+v*y[j],0)]);
        break;
      case "center": {
        const shift=Math.trunc(x.reduce((a,b)=>a+b)/n);
        output=image(x.map(v=>v-shift));
        break;
      }
      case "find": {
        input=x.concat(key);
        const j=x.indexOf(key);
        if(j>=0){output[0]=1;output.writeInt32LE(j,1);}
        break;
      }
      case "prefix":
        input=x.concat(used);
        output=image([x.slice(0,used).reduce((a,b)=>a+b,0)]);
        break;
      case "delta": {
        input=x.concat(y);
        const current=x.map((v,j)=>v-y[j]);
        output=image(current.map((v,j)=>v-history[j]));
        history=status?Array(n).fill(0):current;
        break;
      }
    }
    const arg="["+x+"]"+(input.length===2*n && (kind==="dot" || kind==="delta")?",["+y+"]":
      kind==="prefix"?", "+used:kind==="find"?", "+key:"");
    if(status)output.fill(0);
    // A gate at 990 us leaves exactly the 10 us commit charge.
    // 991 deliberately exceeds the modelled service as an injection.
    const stamp=status===1?i+" "+i+" 0 0 10 10 | ":status===7?i+" "+i+" 1 0 10 991 | ":
      i%64===54?i+" "+i+" 1 0 10 990 | ":"";
    tests.push({input:image(input).toString("hex"),arg,stamp,status,output:output.toString("hex")});
  }
  return tests;
}
const study={pairs:0,programs:0,calls:0,faults:0,rows:[]};
const sources=createHash("sha256"), observations=createHash("sha256");
const dir=mkdtempSync(join(tmpdir(),"clockwing-sizes-"));
const file=join(dir,"trial.cw"), trace=join(dir,"trial.cwr");
const raw=(...args)=>execFileSync(cli,args,{maxBuffer:2**21});
const text=(...args)=>raw(...args).toString().replace(/\r\n/g,"\n").trimEnd();
function check(kind,n,sized,tests) {
  const source=program(kind,n,sized);
  sources.update(source);
  writeFileSync(file,source);
  const rows=compiled.checked(engine.evaluate(47,source));
  assert.equal(rows,text("inspect",file,"--rows"));
  const chosen=rows.split("\n").map(row=>row.split("\t")).filter(row=>row[9]);
  assert.equal(chosen.length,1);
  const [,, ,ops,cells,inputs,outputs]=chosen[0];
  const name=kind+(sized?"["+n+"]":"");
  assert.equal(chosen[0][1],name);
  const timing=engine.evaluate(0,source,host);
  compiled.checked(timing);
  const time=timing.metrics[7];
  assert.equal(time,30+2*Number(ops));
  const deadline=t=>source.replace("1000us",t+"us");
  assert.ok(engine.evaluate(0,deadline(time),host).ok);
  const tooLate=engine.evaluate(0,deadline(time-1),host);
  assert(!tooLate.ok && /deadline/.test(tooLate.text));
  const calls=tests.map(t=>t.stamp+name+"("+t.arg+")").join("\n");
  writeFileSync(trace,calls);
  const {bytes,frames}=compiled.play(engine,source,host,calls);
  assert.deepEqual(Buffer.from(bytes),raw("wasm",file,"profiles/local.host"));
  assert.equal(frames,text("simulate",file,"profiles/local.host",trace,"--frames"));
  const lines=frames.split("\n");
  assert.equal(lines.length,tests.length);
  for(let i=0;i<tests.length;i++){
    const fields=lines[i].split("\t"), expected=tests[i];
    assert.equal(fields[7],expected.input,name+" input "+i);
    assert.equal(+fields[6],expected.status,name+" status "+i);
    assert.equal(fields[8],expected.output,name+" output "+i);
    observations.update(fields.slice(0,9).join("\t")+"\n");
    study.calls++;
    if(expected.status)study.faults++;
  }
  study.programs++;
  return {bytes,frames,usage:{ops:+ops,cells:+cells,input_bytes:+inputs,output_bytes:+outputs,response_us:time}};
}
try {
  for(const kind of workloads){
    for(let n=1;n<=8;n++){
      const tests=cases(kind,n);
      const concrete=check(kind,n,false,tests);
      const family=check(kind,n,true,tests);
      assert.deepEqual(family.bytes,concrete.bytes);
      assert.deepEqual(family.usage,concrete.usage);
      assert.equal(family.frames,concrete.frames);
      const hash=createHash("sha256").update(concrete.bytes).digest("hex");
      study.rows.push({kind,n,...concrete.usage,guest_bytes:concrete.bytes.length,guest_sha256:hash});
      study.pairs++;
    }
    console.log(kind,"all eight pairs agree");
  }
  study.sources_sha256=sources.digest("hex");
  study.observations_sha256=observations.digest("hex");
  const path="research/results/families.json";
  if(process.argv.includes("--check"))assert.deepEqual(study,JSON.parse(read(path)));
  else writeFileSync(path,JSON.stringify(study,null,2)+"\n");
  console.log(study.pairs,"identical guest pairs,",study.calls,"calls,",study.faults,"injected faults");
} finally {
  for(const name of [file,trace]){
    try{unlinkSync(name)}catch(error){if(error.code!=="ENOENT")throw error}
  }
  rmdirSync(dir);
}
