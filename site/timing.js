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
    verdict.textContent=ok?"This phase fits both links":response>d?"Local deadline exceeded":
      !any?"No phase fits both links":x<lo?"The sensor may arrive too late":"The axis sample may expire";
    byId("why").textContent=ok?
      "With "+n+" instructions, phase "+best+" µs tolerates up to ±"+margin+" µs of clock error.":
      response>d?"The task needs "+(response-d)+" µs more than the deadline allows. Reduce the instruction cost.":
      !any?"The largest clock uncertainty this task can tolerate is ±"+margin+" µs.":
      "Move the phase "+(x<lo?"later by at least "+(lo-x):"earlier by at least "+(x-hi))+" µs to fit.";
  }
  controls.forEach(c=>c.addEventListener("input",paint));
  byId("best").onclick=()=>{byId("phase").value=optimal;paint()};
  byId("reset").onclick=()=>{controls.forEach(c=>c.value=c.defaultValue);paint()};
  paint();
}).catch(()=>{byId("verdict").textContent="The compiler could not load. Use the offline kit or reload this page."});
