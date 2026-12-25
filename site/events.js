"use strict";
(() => {
  const ui=byId;
  const {events:data,programs}=window.ClockwingPrograms;
  const files={"events.host":data["events.host"],"../programs/packets.cw":programs.packets.source,
    "../programs/stream.cw":programs.stream.source};
  const presets={base:["3000","6000"], edge:["5994","6000"], late:["5994","6001"]};
  const fmt=v=>v.toLocaleString("en-US");
  let engine,current,replayed;
  const el=(name,value,cls)=>{
    const node=document.createElement(name);
    if(value!==null)node.textContent=String(value);
    if(cls)node.className=cls;
    return node;
  };
  function value(id) {
    const raw=ui(id).value;
    if(!/^\d{1,7}$/.test(raw))throw Error("Enter a nonnegative integer with up to seven digits.");
    return Number(raw);
  }
  function model() {
    const dispatch=value("setup"), entry=value("entryCost");
    const manifest=data["streams.cws"].replace("fifo 3000","fifo "+dispatch)
      .replace("entry 6000","entry "+entry);
    ClockwingSyntax.draw(ui("manifest"),manifest.trimEnd());
    const result=engine.events(manifest,files);
    if(!result.ok)throw Error(result.text);
    const [report,...lines]=result.text.split("\0");
    const handlers=lines.map((line,i)=>{
      const [name,source,profile,,gap,jitter,local,limit,hex]=line.split("\t");
      if(profile!=="events.host"||source!==["../programs/packets.cw","../programs/stream.cw"][i]||
         !/^0061736d(?:[a-f0-9]{2})+$/.test(hex))throw Error("Unexpected handler returned by compiler.");
      return {name,gap:Number(gap),jitter:Number(jitter),service:Number(local)-Number(jitter),
        limit:Number(limit),bytes:Uint8Array.from(hex.match(/../g),s=>parseInt(s,16))};
    });
    const bound=handlers.reduce((n,h)=>n+dispatch+h.service,0);
    if(handlers.length!==2||!report.includes("Capacity 2 jobs")||
        !report.includes("response ≤ "+bound+" ns")||handlers.some(h=>
          h.service<=0 || bound>h.limit || bound>h.gap || bound-h.service>h.jitter))
      throw Error("The displayed calculation differs from the admission report.");
    return {dispatch,entry,manifest,handlers,report,bound};
  }
  function row(values) {
    const tr=el("tr",null);
    for(const v of values) tr.append(el("td",typeof v==="number"?fmt(v):v));
    return tr;
  }
  function diagram({handlers,dispatch,bound}) {
    const bars=ui("bars");
    bars.replaceChildren();
    for(const order of [[0,1],[1,0]]) {
      const strip=el("div",null,"strip");
      for(const i of order) {
        const h=handlers[i];
        const delay=el("span",null,"dispatch"),work=el("span",h.name,"handler-"+i);
        delay.style.width=100*dispatch/bound+"%";
        work.style.width=100*h.service/bound+"%";
        strip.append(delay,work);
      }
      bars.append(strip);
    }
    const [a,b]=handlers;
    ui("equation").textContent=fmt(dispatch)+" + "+fmt(a.service)+" + "+fmt(dispatch)+" + "+
      fmt(b.service)+" = "+fmt(bound)+" ns in either order.";
  }
  function replay() {
    ui("archive").disabled=true;
    ui("saved").textContent="";
    ui("timeline").replaceChildren();
    ui("records").hidden=true;
    ui("traceStatus").classList.remove("issue");
    replayed=null;
    if(!current) {
      ui("traceStatus").textContent="Resolve the admission error to replay this trace.";
      return;
    }
    try {
      const trace=ui("arrivals").value;
      if(!trace.trim())throw Error("Add at least one arrival.");
      const result=engine.events(current.manifest,files,trace);
      if(!result.ok)throw Error(result.text);
      const lines=result.text.trimEnd().split("\n").slice(1);
      if(lines.length===0)throw Error("Add at least one arrival.");
      let longest=0n;
      const rows=lines.map(line=>{
        // CLI times are unsigned 64-bit values. Never round them to IEEE 754.
        const fields=line.trim().split(/\s+/).map(BigInt);
        if(fields.length!==7)throw Error("Unexpected trace record.");
        const [arrival,index,pending,start,finish,response]=fields;
        longest=response>longest?response:longest;
        return row([fmt(arrival),current.handlers[Number(index)].name,fmt(pending),fmt(start),fmt(finish),fmt(response)]);
      });
      ui("timeline").replaceChildren(...rows);
      ui("records").hidden=false;
      ui("traceStatus").textContent=lines.length+(lines.length===1?" arrival":" arrivals")+
        " · Longest response "+fmt(longest)+" ns";
      replayed={trace,timeline:result.text};
      ui("archive").disabled=false;
    } catch(e) {
      ui("traceStatus").classList.add("issue");
      ui("traceStatus").textContent=e.message;
    }
  }
  function check() {
    current=null;
    ui("report").textContent=ui("manifest").textContent="";
    ui("admitted").hidden=true;
    ui("bounds").replaceChildren();
    ui("bars").replaceChildren();
    for(const [key,[a,b]] of Object.entries(presets)){
      const node=document.querySelector('[data-demo="'+key+'"]');
      node.setAttribute("aria-pressed",String(ui("setup").value===a&&ui("entryCost").value===b));
    }
    try {
      const proposal=model();
      const {bound,report,handlers}=proposal;
      ui("report").textContent=report;
      ui("verdict").textContent="Admitted under assumptions · "+fmt(bound)+" ns response bound";
      ui("rationale").textContent="Capacity 2, including the running job. This bound applies to each handler for every legal order of arrival.";
      for(const h of handlers)ui("bounds").append(row([h.name,h.service,bound-h.service,h.limit,h.limit-bound]));
      diagram(proposal);
      ui("admitted").hidden=false;
      current=proposal;
    } catch(e) {
      ui("verdict").textContent="Admission refused";
      ui("rationale").textContent=e.message;
    }
    ui("verdict").parentNode.classList.toggle("issue",!current);
    replay();
  }
  function archive() {
    check();
    if(!current || !replayed)return;
    try {
      const proof=engine.events(current.manifest,files,true);
      if(!proof.ok)throw Error(proof.text);
      const instructions=[
        "Clockwing 0.8.10 · Event model for two sporadic handlers","",
        "Research preview. Use simulated I/O only. Run code at your own risk.",
        "The files are proof inputs. The browser has not checked a Lean theorem.",
        "Use the trusted kit, CLI and review tools. Never run downloaded proof scripts.",
        "Extract into a new trial directory under the kit, then run from the kit root.","",
        ui("eventCommands").textContent,"",
        "The simulation checks the supplied trace only. The proof covers all legal arrivals",
        "under the specified bounds and scheduling assumptions. No physical timing was measured.",""
      ].join("\n");
      const bytes=ClockwingEvidence.zip([
        ["README.txt",instructions],
        ["events/streams.cws",current.manifest],["events/events.host",files["events.host"]],
        ["programs/packets.cw",programs.packets.source],["programs/stream.cw",programs.stream.source],
        ["events/arrivals.txt",replayed.trace],["timeline.txt",replayed.timeline],
        ["generated/System.lean",proof.text],["generated/schedule.txt",current.report],
        ...current.handlers.map((h,i)=>["generated/task-"+i+".wasm",h.bytes])
      ]);
      const a=document.createElement("a");
      a.download="clockwing-events.zip";
      a.href=URL.createObjectURL(new Blob([bytes],{type:"application/zip"}));
      a.click();
      setTimeout(()=>URL.revokeObjectURL(a.href),10000);
      ui("saved").classList.remove("issue");
      ui("saved").textContent="Proof inputs prepared · Run the checks below.";
    } catch(e) {
      ui("saved").classList.add("issue");
      ui("saved").textContent=e.message;
    }
  }

  async function init() {
    engine=await loadEngine();
    for(const [name,source] of Object.entries(files)) {
      const pre=el("pre",null,"tokens");
      ClockwingSyntax.draw(pre,source);
      const box=el("div",null,"source");
      box.append(el("div",name,"filebar"),pre);
      ui("sources").append(box);
    }
    for(const id of ["setup","entryCost","arrivals","reset","early"])ui(id).disabled=false;
    ui("setup").oninput=ui("entryCost").oninput=check;
    ui("arrivals").value=data["arrivals.txt"];
    ui("arrivals").oninput=replay;
    ui("reset").onclick=()=>{ui("arrivals").value=data["arrivals.txt"];replay()};
    ui("early").onclick=()=>{ui("arrivals").value="0 1\n749999 1\n";replay()};
    ui("archive").onclick=archive;
    for(const b of document.querySelectorAll("[data-demo]")){
      b.disabled=false;
      b.onclick=()=>{
        [ui("setup").value,ui("entryCost").value]=presets[b.dataset.demo];
        check();
      };
    }
    check();
  }
  init().catch(e=>{
    ui("verdict").textContent="Compiler unavailable";
    ui("rationale").textContent=e.message;
  });
})();
