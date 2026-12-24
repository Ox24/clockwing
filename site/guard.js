"use strict";
// This illustration keeps the checked diverter profile fixed. The controller
// is an actual direct Wasm module. Its recipient is the Rust guard simulator.
function startGuard(task,evaluate){
  const module=evaluate(9,task.source,task.profile);
  if(!module.ok)throw Error(module.text);
  const bytes=Uint8Array.from(module.text.match(/../g),b=>parseInt(b,16));
  const code=new WebAssembly.Module(bytes);
  const slider=byId("delay");
  const buttons=[...document.querySelectorAll("[data-guard]")];
  const variant=new URLSearchParams(location.search).get("guard");
  let mode=buttons.some(b=>b.dataset.guard===variant)?variant:"stall";
  function paint(){
    const arrival=Number(slider.value);
    const wasm=new WebAssembly.Instance(code).exports;
    const script=new Map(), deliver=mode!=="stall";
    for(let i=0;i<3;i++){
      const release=180+i*1000;
      script.set(release,i===0?"arm 1 235":"sample 235");
      for(const [offset,value] of [1,1,0].entries()){
        if(wasm.put(offset,value)!==0)throw Error("Input write refused");
      }
      if(wasm.begin(i,i,1,240,5)!==0)throw Error("Scan refused");
      const status=wasm.finish(48);
      if(status!==0)throw Error("Controller rejected fixture");
      if(i<2 || deliver){
        const epoch=(i===2 && mode==="old")?0:1;
        script.set(release+[48,64,arrival][i],
          ["submit",epoch,i,status,wasm.get(0),wasm.get(1)].join(" "));
      }
    }
    // The following release is healthy. Nothing more arrives from the sender.
    script.set(3180,"sample 235");
    for(const t of [1254,2254,2271,3253,3254])if(!script.has(t))script.set(t,"observe");
    const trace=[...script].sort(([a],[b])=>a-b).map(([time,event])=>time+" "+event).join("\n");
    const result=evaluate(12,task.source,task.profile,trace);
    if(!result.ok)throw Error(result.text);
    const rows=result.text.trim().split("\n").slice(1).map(line=>line.split(" "));
    const previous=rows.find(r=>r[0]==="1254");
    const current=rows.find(r=>r[0]==="2254");
    const firstFault=rows.find(r=>r[4]!=="Ok");
    const pass=current[7]==="1";
    const last=rows.filter(r=>r[6]==="1").at(-1);
    if(previous[8]!=="1" || !firstFault || !last ||
       pass && (firstFault[0]!=="3254" || firstFault[4]!=="Missing" ||
               !rows.some(r=>r[0]==="3253"&&r[8]==="1")))throw Error("Unexpected guard decision");
    const gap=(Number(firstFault[0])-Number(last[0])).toLocaleString("en-US");
    buttons.forEach(b=>b.setAttribute("aria-pressed",String(mode===b.dataset.guard)));
    slider.disabled=!deliver;
    byId("delivery").textContent=deliver?arrival+" µs":"Missing";
    slider.setAttribute("aria-valuetext",arrival+" microseconds after release");
    const pointer=byId("requestPoint");
    pointer.hidden=!deliver;
    pointer.style.left=(arrival-48)/42*100+"%";
    pointer.classList.toggle("refused",!pass);
    const verdict=byId("guardResult");
    verdict.className=pass?"pass":"fail";
    const when=pass?74:Number(firstFault[1]);
    verdict.textContent=pass?"Open at tick 74":"Fallback at tick "+when;
    byId("beforeGuard").textContent=previous[8]==="1"?"Open":"Inhibited";
    byId("afterGuard").textContent=current[8]==="1"?"Open":"Inhibited";
    byId("afterGuard").className=verdict.className;
    byId("guardReason").textContent=pass?
      "The guard waits "+(74-arrival)+" ticks before publishing. If the sender then stays silent, fallback follows "+gap+" µs after this offer. The command stays visible for 1,000 µs.":
      current[4]==="Window"?"The result arrives after the last allowed tick, 64. The guard disarms on that edge.":
      current[4]==="Ticket"?"The result belongs to an earlier session. The guard disarms and selects the fallback immediately.":
      deliver?"At tick 74 the guard has no result. A later submission cannot restore the command.":
      "The controller stops sending. The guard selects the fallback "+gap+" µs after the previous offer and stays disarmed until a supervised restart.";
  }
  buttons.forEach(b=>{b.disabled=false;b.onclick=()=>{mode=b.dataset.guard;paint()}});
  slider.oninput=paint;
  paint();
}
