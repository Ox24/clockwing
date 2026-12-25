// Compare a structural sufficiency test with the exact last return
// function over all possible initial memories and common suffixes.
import {readFileSync,writeFileSync,mkdtempSync,unlinkSync,rmdirSync} from "node:fs";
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
const folder=mkdtempSync(join(tmpdir(),"clockwing-memory-")), files=new Set();
function write(name,bytes) {
  const path=join(folder,name);
  files.add(path);
  writeFileSync(path,bytes);
  return path;
}

// Each expression is independently selectable for the two staged
// assignments and the return. The last two test semantic cancellation
// and identical arms. Even a hidden feedback loop can be harmless.
const grammar=["x","a","b","a != b","x && a","if x { a } else { b }",
               "!b","a != a","if a { x } else { x }"];
function ref(k,a,b,x) {
  return [x,a,b,a^b,x&a,x?a:b,b^1,0,x][k];
}
function source(i,j,k,seed,n) {
  const clause=n===null?"":" history "+n;
  return "fn transition(x: bool) -> bool"+clause+" { "+
    "state a:bool = "+Boolean(seed&1)+"; state b:bool = "+Boolean(seed&2)+"; "+
    "let u = "+grammar[i]+"; let v = "+grammar[j]+"; let y = "+grammar[k]+"; "+
    "a = u; b = v; return y; } entry transition every 1ms deadline 200us fallback false;\n";
}
const sources=createHash("sha256"), executions=createHash("sha256");
const stats={rules:grammar,programs:0,guest_variants:0,scenarios:0,successful_calls:0,
             conservative_cases:[], resets:0,decisions:0,accepted:0,refused:0,conservative:0,incorrect:0,baseline_accepted:0,recovered:0,
             windows:[0,1,2].map(n=>({n,determined:0,accepted:0,conservative:0,refused:0,baseline_accepted:0,recovered:0}))};
// Baseline before the equal-register rule. Bits track possible reads
// of cell a and cell b. The final conditional already folds to x during
// lowering. x != x here would depend on no cell, but a != a reads a.
function baseline(i,j,k,n) {
  const sources=[0,1,2,3,1,3,2,1,0];
  let mask=sources[k];
  for(let t=0;t<n;t++)mask=(mask&1?sources[i]:0)|(mask&2?sources[j]:0);
  return mask===0;
}
const compare=[];
function run(i,j,k,seed,bytes,sets) {
  const module=new WebAssembly.Module(bytes);
  assert.deepEqual(WebAssembly.Module.imports(module),[]);
  const g=new WebAssembly.Instance(module).exports;
  stats.guest_variants++;
  for(let suffix=0;suffix<8;suffix++){
    let a=seed&1,b=seed>>1;
    for(let n=0;n<3;n++){
      const x=(suffix>>n)&1, y=ref(k,a,b,x);
      const key=suffix%2**(n+1);
      sets[n][key].add(y);
      [a,b]=[ref(i,a,b,x),ref(j,a,b,x)];
      assert.equal(g.put(0,x),0);
      assert.equal(g.begin(0,0,1,0,10),0);
      assert.equal(g.finish(190),0);
      assert.equal(g.get(0),y);
      executions.update(Buffer.from([seed,suffix,n,x,y]));
      stats.successful_calls++;
    }
    // Return to the specified seed, alternating two different fault paths.
    const late=suffix%2;
    assert.equal(g.begin(0,0,late,0,10),0);
    assert.equal(g.finish(late?191:10),late?7:1);
    assert.equal(g.get(0),0);
    stats.resets++;
    stats.scenarios++;
  }
}
function bare(src) {
  const result=engine.evaluate(9,src,host);
  assert.ok(result.ok,result.text.slice(0,200));
  return Buffer.from(result.text,"hex");
}

function study(i,j,k) {
  const id=stats.programs++;
  const sets=[2,4,8].map(n=>Array.from({length:n},()=>new Set()));
  let guest;
  for(let seed=0;seed<4;seed++){
    const src=source(i,j,k,seed,null), bytes=bare(src);
    sources.update(src);
    run(i,j,k,seed,bytes,sets);
    if(seed===0) {
      guest=bytes;
      write(id+".wasm",guest);
    }
  }
  for(const window of stats.windows) {
    const n=window.n;
    const exact=sets[n].every(rs=>rs.size===1);
    const src=source(i,j,k,0,n), web=engine.evaluate(9,src,host);
    sources.update(src);
    const path=write("candidate.cw",src);
    const native=spawnSync(cli,["wasm",path,"profiles/local.host"],{windowsHide:true,timeout:60000});
    if(native.error)throw native.error;
    assert.equal(native.status,web.ok?0:1,src);
    if(baseline(i,j,k,n)){
      stats.baseline_accepted++;
      window.baseline_accepted++;
      assert.ok(web.ok,"regressed on "+src);
    }else if(web.ok){
      stats.recovered++;
      window.recovered++;
    }
    if(web.ok){
      assert.deepEqual(Buffer.from(web.text,"hex"),guest);
      assert.deepEqual(native.stdout,guest);
      stats.accepted++;
      window.accepted++;
      if(!exact)stats.incorrect++;
      assert.ok(exact,src);
    }else{
      assert.match(web.text,/cannot establish history/);
      assert.match(native.stderr.toString(),/cannot establish history/);
      stats.refused++;
      window.refused++;
      if(exact){
        stats.conservative++;
        window.conservative++;
        // Classify the two updates by their truth tables, separately
        // from the compiler masks and the exact suffix test above.
        const relation=new Set();
        for(let old=0;old<4;old++)for(let x=0;x<2;x++){
          const a=old&1,b=old>>1;
          relation.add(ref(i,a,b,x)^ref(j,a,b,x));
        }
        const update_relation=relation.size>1?"other":relation.has(1)?"complementary":"equal";
        stats.conservative_cases.push({id,n,a:grammar[i],b:grammar[j],result:grammar[k],update_relation});
      }
    }
    if(exact)window.determined++;
    stats.decisions++;
    compare.push(id+"\t"+Number(web.ok)+"\t"+src);
  }
  if(stats.programs%100===0)console.log(stats.programs,"state machines");
}

try{
  const quick=process.argv.includes("--smoke");
  for(let id=0;id<grammar.length**3;id++){
    if(quick && id%23!==0)continue;
    const m=grammar.length;
    study(id%m,Math.floor(id/m)%m,Math.floor(id/m/m));
  }
  write("cases.tsv",compare.join(""));
  execFileSync("lake",["build","Clockwing.Origin"],{windowsHide:true,timeout:900000,maxBuffer:2**24});
  const result=execFileSync("lake",["env","lean","--tstack=65536","-j1","--run",
    "tools/ReadRetention.lean",folder],{encoding:"utf8",windowsHide:true,timeout:480000});
  assert.equal(result.trim(),stats.decisions+" cases and "+stats.accepted+" encodings agreed.");
  stats.sources_sha256=sources.digest("hex");
  stats.executions_sha256=executions.digest("hex");
  const path="research/results/retention.json";
  if(process.argv.includes("--check"))assert.deepEqual(stats,JSON.parse(read(path)));
  else if(!quick)writeFileSync(path,JSON.stringify(stats,null,2)+"\n");
  console.log(stats);
}finally{
  for(const file of files)unlinkSync(file);
  rmdirSync(folder);
}
