// The same WebAssembly and JS run in the interactive page. Compare their
// results with the native compiler and the separate Python/C experiment.
const assert=require("node:assert/strict");
const fs=require("node:fs");
const {createHash}=require("node:crypto");
const {loadEngine}=require("../site/engine.js");
const {losses,byte,adjust}=require("../site/register.js");
const file=path=>fs.readFileSync(path,"utf8");
const report=JSON.parse(file("research/results/latches.json"));

function fixtures({examples,evaluate}){
  assert.deepEqual(examples.filter(x=>x.layout).map(x=>x.name),["diverter","limit","settle","rank"]);
  for(const d of examples.filter(x=>x.layout)){
    const run=(mode,log=d.records,layout=d.layout)=>evaluate(mode,d.source,d.profile,layout,log);
    const artifact=name=>file("dist/devices/"+d.name+"/"+name);
    for(const [mode,name] of [[19,"layout.txt"],[20,"trace.csv"],[21,"trace.csv"],[22,"Device.lean"],[23,"controller.rs"]]){
      const r=run(mode);
      assert(r.ok,r.text);
      assert.equal(r.text,artifact(name));
    }
    if(d.faults){
      const replay=run(20,d.faults),audit=run(21,d.faults);
      assert(replay.ok);
      assert.equal(replay.text,artifact("faults.csv"));
      assert(!audit.ok && audit.text.startsWith(replay.text) && /failed the observation audit/.test(audit.text));
    }
    for(const m of [19,20,21,22,23])assert(!run(m,d.records,adjust(d.layout,0,20)).ok);
    assert(!run(20,d.records+"\0").ok);
    assert(!run(20,"a".repeat(262145)).ok);
    assert(!run(20,"").ok);
  }
  console.log("Four browser device drivers, Lean files and six event logs match native output");
}

function calendar({examples,evaluate}){
  const d=examples.find(x=>x.name==="diverter");
  const sum=createHash("sha256");
  const histogram=[];
  for(let u=0;u<=20;u++){
    let fixed=0,feasible=0,points=0;
    for(let latest=32;latest<=130;latest++){
      const call=x=>evaluate(19,d.source,d.profile,adjust(d.layout,x,u,latest));
      const {ok,metrics}=call(360);
      assert.equal(metrics[5],latest);
      assert.equal(metrics[9],u);
      const lo=metrics[12]+u,hi=metrics[13]-u;
      const allowed=[];
      for(let x=0;x<1000;x++)if(x>=lo && x<=hi)allowed.push(x);
      assert.equal(ok,allowed.includes(360));
      for(const x of new Set([lo-1,lo,hi,hi+1,metrics[14]]))assert.equal(call(x).ok,allowed.includes(x));
      assert.equal(allowed.length>0,metrics[15]>=metrics[2]);
      points+=allowed.length;feasible+=Number(allowed.length>0);fixed+=Number(ok);
      sum.update(u+","+latest+","+allowed.join(",")+"\n");
    }
    histogram.push({uncertainty:u,feasible,fixed,points});
  }
  assert.deepEqual(histogram,report.phases.histogram);
  assert.equal(sum.digest("hex"),report.phases.calendar_sha256);
  console.log("2,079 intervals and all endpoint checks agree with 2,079,000 integer trials");
}

function sweep(engine){
  const sum=createHash("sha256"),groups=new Map(),both=new Map(),tagged=new Map();
  let same=0,miss=0,alias=0,blind=0,masked=0;
  for(let mask=0;mask<4096;mask++){
    const run=losses(engine,mask),rows=run.rows;
    const commands=rows.map(r=>byte(r.selected_image,5)).join();
    const marked=rows.map(r=>r.selected_image.slice(10,14)).join();
    function add(map,key,expected){
      const group=map.get(key)||{size:0,expected};
      assert.equal(group.expected,expected);
      group.size++;map.set(key,group);
    }
    add(groups,commands,run.commands);
    add(both,marked,run.marked);
    const ranks=losses(engine,mask,true);
    add(tagged,ranks.rows.map(r=>r.selected_image.slice(10,14)).join(),ranks.marked);
    assert.equal(ranks.marked,1);
    assert.equal(ranks.commands,run.commands);
    let decoded=0;
    for(const [i,r] of ranks.rows.entries()){
      assert.equal(byte(r.shadow,6),report.rank.tags[i+1]);
      assert.equal(byte(r.shadow,5),byte(rows[i].shadow,5));
      if(r.selected_image.slice(10,14)!==r.shadow.slice(10,14))decoded|=1<<i;
    }
    assert.equal(decoded,mask);
    assert.equal(run.firstMarker,mask===0?0:32-Math.clz32(mask&-mask));
    if(!run.firstCommand && mask!==0){
      blind++;
      if(!run.firstMarker)masked++;
    }
    for(const [i,r] of rows.entries()){
      const gap=Number(r.job)-Number(r.selected_job);
      const issued=byte(r.shadow,5),selected=byte(r.selected_image,5);
      assert.equal(Number(r.age_upper_ns),420000+gap*1000000);
      assert.equal(gap!==0,!!(mask&(1<<i)));
      assert.equal(r.marker,gap%2?"Mismatch":"Match");
      if(gap && issued===selected){
        same++;if(gap%2===0)alias++;
      }
      if(r.marker==="Mismatch")miss++;
      sum.update(Buffer.from([i+1,gap,issued,selected]));
    }
  }
  for(const map of [groups,both,tagged])for(const g of map.values())assert.equal(g.size,g.expected);
  const rec=report.register;
  assert.deepEqual([groups.size,both.size,tagged.size],[109,2283,4096]);
  assert.equal(sum.digest("hex"),rec.digest);
  assert.deepEqual([same,miss,alias,blind,masked],
    [rec.same,rec.marker_mismatch,rec.isolated_aliases,rec.hidden_patterns,rec.marked_hidden]);
  console.log("4,096 delivery masks,",groups.size,"command histories,",both.size,"with parity,",tagged.size,"with three bits, all group sizes exact");
}

// Enumerate masks for each detector sequence. The whole observation fits
// exactly in 12 base-16 digits, below 2^53. The initial register is fixed.
function countHistories(issued){
  const words=new Set();
  function append(i,held,word){
    if(i===issued.length){words.add(word);return;}
    append(i+1,held,16*word+held);
    append(i+1,issued[i],16*word+issued[i]);
  }
  append(1,issued[0],0);
  return words.size;
}

function allInputs(engine){
  const digest=createHash("sha256");
  const distinct=new Set();
  for(let n=0;n<4096;n++){
    const signal=n.toString(2).padStart(12,"0").split("").reverse().join("");
    const a=losses(engine,0,false,signal).rows,b=losses(engine,0,true,signal).rows;
    const commands=[0,...a.map(r=>Number(byte(r.shadow,5)===0x85))];
    distinct.add(commands.join(""));
    const ranks=commands.map((x,k)=>commands.slice(0,k).filter(c=>c===x).length);
    const tags=[0,...b.map(r=>byte(r.shadow,6))];
    assert.deepEqual(tags,ranks.map(r=>r%7));
    assert.deepEqual(b.map(r=>byte(r.shadow,5)),a.map(r=>byte(r.shadow,5)));
    const encode=next=>commands.map((c,i)=>8*c+next(i));
    const sequences=[commands,encode(i=>i%2),encode(i=>i%8),encode(i=>tags[i]),
      encode(i=>ranks[i]%8),encode(i=>i%7),encode(i=>ranks[i]%2),encode(i=>i%4),encode(i=>ranks[i]%4)];
    const counts=sequences.map(countHistories);
    digest.update(counts.join(",")+"\n");
  }
  assert.equal(distinct.size,report.inputs.commands);
  assert.equal(digest.digest("hex"),report.inputs.digest);
  console.log("All 16,777,216 input and loss combinations agree for nine encodings");
}

(async()=>{
  const engine=await loadEngine({wasm:fs.readFileSync("site/compiler.wasm").toString("base64"),
    examples:JSON.parse(file("site/examples.json"))});
  fixtures(engine);
  calendar(engine);
  sweep(engine);
  allInputs(engine);
})().catch(err=>{console.error(err);process.exitCode=1;});
