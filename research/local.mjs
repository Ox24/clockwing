// Check the local admission rule at its three inclusive boundaries.
// The oracle only needs the length of the initial instruction listing.
// This study uses hypothetical prices, with no timestamps from the host.
import {readFileSync,writeFileSync,mkdtempSync,unlinkSync,rmdirSync} from "node:fs";
import {resolve,join} from "node:path";
import {tmpdir} from "node:os";
import {createHash} from "node:crypto";
import {spawnSync} from "node:child_process";
import assert from "node:assert/strict";
import {loadEngine} from "../site/engine.js";

const kit=process.argv.includes("--kit"), read=f=>readFileSync(f,"utf8").replace(/\r/g,"");
const compiler=kit? JSON.parse(read("workbench/engine.js").split(";\n",1)[0].slice("window.clockwingOffline=".length))
   : {wasm:readFileSync("site/compiler.wasm").toString("base64"),examples:[]};
const engine=await loadEngine(compiler);
const cli=resolve(kit?".":"target/release",process.platform==="win32"?"clockwing.exe":"clockwing");
const folder=kit?"programs/generated":"dist/programs";
const programs=Object.entries(JSON.parse(read("programs/examples.json"))).filter(([,p])=>!p.library);
const memory=4*256+2*16*4+128;
const prices=[[0,1,1,1],[10,10,2,10],[31,2,9,3],[2,255,1,127],[12,400,4,91],[1000,1,1,1]];
const study={units:"microseconds, bytes",prices,programs:{},checks:0,admitted:0,refused:0,
  separation_refusals:0,large_bound_refusals:0,native_comparisons:0};
const data=createHash("sha256");
function profile([j,b,k,h],mem) {
  return "jitter "+j+"\nfixed "+b+"\nstep "+k+"\ncommit "+h+"\nmemory "+mem+"\nphase 0\nskew 0\n";
}
function changed(src,kind,separation,deadline,fresh){
  const prefix=kind==="call"?"":kind+" "+separation+"us ";
  const line=" "+prefix+"deadline "+deadline+"us fresh "+fresh+"us fallback ";
  assert.equal(src.match(/^entry /gm)?.length,1);
  return src.replace(/^(entry\s+\S+)\s+.*?\s+fallback\s+/m,"$1"+line);
}
const work=mkdtempSync(join(tmpdir(),"clockwing-local-"));
const file=join(work,"trial.cw"),host=join(work,"local.host");
function native(source,config,expected,log){
  writeFileSync(file,source);
  writeFileSync(host,config);
  const p=spawnSync(cli,["check",file,host],{encoding:"utf8",timeout:30000,windowsHide:true});
  assert.equal(p.status,expected?0:1,p.stderr);
  assert.equal((p.stdout+p.stderr).trimEnd().replace(/\r/g,""),log.trimEnd());
  study.native_comparisons++;
}
function check(name){
  const src=read("programs/"+name+".cw");
  const listing=read(folder+"/"+name+"/listing.txt");
  const n=listing.split("\n").filter(l=>/^\s*\d+\s+line\s+\d+/.test(l)).length;
  assert(n>=1&&n<=256,name);
  study.programs[name]=n;
  data.update(src);
  const offsets=[-1,0,1];
  for(const [j,b,k,h] of prices){
    const c=b+n*k+h,r=j+c;
    for(const kind of ["call","every","sporadic"]){
      // A periodic task takes its local snapshot on wake. An argument
      // present at invocation has already aged during the start delay.
      const oldest=kind==="every"?c:r;
      for(const dt of offsets)for(const df of offsets)for(const dm of offsets){
        const d=r+dt,f=oldest+df,m=memory+dm;
        const config=profile([j,b,k,h],m),source=changed(src,kind,d,d,f);
        const result=engine.evaluate(0,source,config);
        const accept=dt>=0&&df>=0&&dm>=0;
        assert.equal(result.ok,accept,[name,kind,d,f,m,r,c,result.text].join(" · "));
        assert.equal(result.metrics[7],r);
        if(accept)study.admitted++;else study.refused++;
        study.checks++;
        data.update(JSON.stringify([name,j,b,k,h,kind,d,f,m,result.ok,result.metrics[7]])+"\n");
        // On the example profile compare the tight case and each
        // single violation separately with the native compiler.
        if(j===10 && dt<=0 && df<=0 && dm<=0 && dt+df+dm>=-1)
          native(source,config,accept,result.text);
      }
      if(kind!=="call"){
        const bad=changed(src,kind,r-1,r,oldest);
        const result=engine.evaluate(0,bad,profile([j,b,k,h],memory));
        assert(!result.ok && /deadline|period|separation/.test(result.text),name);
        study.separation_refusals++;
      }
    }
  }
  // Distinguish an arithmetic refusal from a malformed source.
  const big=2147483647;
  const source=changed(src,"call",0,big,big);
  assert(engine.evaluate(0,source,profile(prices[1],memory)).ok);
  for(const p of [[big,1,1,1],[0,1,big,1],[0,big,1,1],[0,1,1,big]]){
    const result=engine.evaluate(0,source,profile(p,memory));
    assert(!result.ok && /response exceeds deadline/.test(result.text),name+" "+result.text);
    study.large_bound_refusals++;
  }
}

try{
  for(const [name] of programs)check(name);
  const groups=programs.length*prices.length*3;
  assert.equal(study.checks,27*groups);
  assert.equal(study.admitted,8*groups);
  assert.equal(study.refused,19*groups);
  assert.equal(study.native_comparisons,12*programs.length);
  study.inputs_and_decisions_sha256=data.digest("hex");
  const path="research/results/local.json";
  if(process.argv.includes("--check"))assert.deepEqual(study,JSON.parse(read(path)));
  else writeFileSync(path,JSON.stringify(study,null,2)+"\n");
  console.log(study.checks,"local cases,",study.admitted,"accepted,",study.refused,"refused,",
    study.native_comparisons,"native comparisons,",study.separation_refusals,"invalid intervals and",
    study.large_bound_refusals,"large responses refused");
}finally{
  for(const p of [file,host]){
    try{unlinkSync(p)}catch(error){if(error.code!=="ENOENT")throw error}
  }
  rmdirSync(work);
}
