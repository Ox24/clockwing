"use strict";
loadEngine().then(({examples,evaluate})=>{
  const task=examples.find(e=>e.name==="diverter");
  const controls=["phase","skew","step"].map(byId);
  let optimal;
  function paint(){
    const config=Object.fromEntries(controls.map(c=>[c.id,c.value]));
    const {ok,metrics:m}=evaluate(0,task.source,retime(task.profile,config));
    const [n,t,d,x,r,,,response,limit,,lo,hi,best,margin]=m;
    const any=lo<=hi&&response<=d;
    optimal=best;
    byId("phaseValue").value=x+" µs";
    byId("skewValue").value="±"+r+" µs";
    byId("stepValue").value=config.step+" µs";
    byId("best").disabled=!any;
    byId("transfer").href="lab.html?task=diverter&"+new URLSearchParams(config);
    byId("response").textContent=response+" / "+d+" µs";
    byId("window").textContent=any?lo+"–"+hi+" µs":"None";
    byId("ceiling").textContent=limit+" slots";
    byId("band").style.left=(100*lo/t)+"%";
    byId("band").style.width=(any?100*(hi-lo+1)/t:0)+"%";
    byId("pointer").style.left=(100*x/t)+"%";
    byId("pointerText").textContent=x+" µs";
    byId("pointerText").style.transform="translateX("+(-Math.max(0,Math.min(100,(x-50)/9)))+"%)";
    const verdict=byId("verdict");
    verdict.className=ok?"pass":"fail";
    verdict.textContent=ok?"Both input contracts hold":response>d?"Local deadline exceeded":
      !any?"All phases violate an input contract":x<lo?"The sensor may arrive too late":"The axis sample may expire";
    byId("why").textContent=ok?
      "With "+n+" instructions, phase "+best+" µs tolerates up to ±"+margin+" µs of clock error.":
      response>d?"The response bound is "+(response-d)+" µs more than the deadline allows. The declared deadline cannot be guaranteed.":
      !any?"The largest clock uncertainty this task can tolerate is ±"+margin+" µs.":
      "Move the phase "+(x<lo?"later by at least "+(lo-x):"earlier by at least "+(x-hi))+" µs.";
  }
  controls.forEach(c=>c.addEventListener("input",paint));
  byId("best").onclick=()=>{byId("phase").value=optimal;paint()};
  byId("reset").onclick=()=>{controls.forEach(c=>c.value=c.defaultValue);paint()};
  paint();
  const ready=byId("readyClaim"),never=byId("neverClaim");
  function checkClaim(strong){
    const source=chooseClaim(task.source,strong);
    const search=evaluate(1,source);
    const example=evaluate(5,source,task.profile,task.trace);
    if(!example.ok)throw Error(example.text);
    const samples=example.text.trim().split("\n").slice(1,3).map(line=>line.split(" "));
    const describe=row=>row[1]!=="Ok"?"Rejected · fallback":row[2]==="1"?"Open":"Closed";
    byId("firstSample").textContent=describe(samples[0]);
    byId("secondSample").textContent=describe(samples[1]);
    byId("secondSample").className=search.ok?"pass":"fail";
    ready.setAttribute("aria-pressed",String(!strong));
    never.setAttribute("aria-pressed",String(strong));
    byId("claimCode").textContent=source.split("\n").find(s=>s.startsWith("assert "));
    const result=byId("claimResult");
    result.className=search.ok?"pass":"fail";
    result.textContent=search.ok?"All reachable transitions passed":search.text.split(",")[0];
    byId("claimWhy").textContent=search.ok?
      search.text.split("\n").slice(1,3).join(" · ")+". The second sample permits opening.":
      "The shortest failing trace has two rows with detection and readiness set and blockage clear. The failed assertion inhibits the output.";
    byId("editClaim").href="lab.html?task=diverter&claim="+(strong?"never":"ready");
  }
  ready.disabled=never.disabled=false;
  ready.onclick=()=>checkClaim(false);
  never.onclick=()=>checkClaim(true);
  checkClaim(false);
  try{startFilter(examples.find(e=>e.name==="level"),evaluate)}catch(e){
    byId("filterResult").textContent="Filter unavailable. "+e.message;
  }
  try{startGuard(task,evaluate)}catch(e){
    byId("guardResult").textContent="Guard unavailable. "+e.message;
  }
}).catch(()=>{
  byId("verdict").textContent="The compiler could not load. Use the offline kit or reload this page.";
  byId("claimResult").textContent="Explorer unavailable.";
});

function startFilter(task,evaluate){
  const module=evaluate(9,task.source,task.profile);
  const bound=evaluate(16,task.source,task.profile);
  if(!module.ok||!bound.ok)throw Error("Check the Level example.");
  const bytes=Uint8Array.from(module.text.match(/../g),b=>parseInt(b,16));
  const buttons=[...document.querySelectorAll("[data-path]")];
  const peak=bound.metrics[3], input=new Uint8Array(128);
  new DataView(input.buffer).setInt32(0,800,true);
  function paint(name){
    const machine=pathProbe.subject(bytes,inspectController);
    machine.cycle([0,0,1,0,0],1,input);
    const invalid=name==="invalid";
    const age=name==="stale"?90:89;
    const run=machine.cycle([1,1,+!invalid,age,0],1,input);
    const value=new DataView(Uint8Array.from(run.output).buffer).getInt32(0,true);
    const result=byId("filterResult");
    result.className=run.status===0?"pass":"fail";
    result.textContent=run.label+" · "+run.total+" opcodes";
    byId("filterValue").textContent=String(value);
    byId("filterPeak").textContent=peak+" opcodes";
    byId("filterBegin").style.width=(100*run.begin/peak)+"%";
    byId("filterEnd").style.width=(100*run.finish/peak)+"%";
    byId("filterA").textContent=run.begin+" begin";
    byId("filterB").textContent=run.finish+" finish";
    byId("filterWhy").textContent=invalid?
      "The input flag fails before the filter runs. The controller restores its initial state and writes zero.":
      age+" µs at the snapshot + 1 µs of work + 10 µs reserved for publication = "+(age+11)+" µs. "+
      (run.status===0?"Exactly at the 100 µs limit, the filter publishes 350.":
        "That exceeds the 100 µs limit. The stale branch resets the state and writes zero.");
    buttons.forEach(b=>b.setAttribute("aria-pressed",String(name===b.dataset.path)));
  }
  buttons.forEach(b=>{b.disabled=false;b.onclick=()=>paint(b.dataset.path)});
  paint("stale");
}
