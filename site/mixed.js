"use strict";
(() => {
  const ui=byId;
  const {events:data,programs}=window.ClockwingPrograms;
  const buttons=group=>Array.from(document.querySelectorAll("[data-"+group+"]"));
  const fmt=value=>value.toLocaleString("en-US");
  const presets={base:[200,3000],partial:[55,3000],unknown:[53,3000],miss:[0,100001]};
  const make=(name,value,cls)=>{
    const node=document.createElement(name);
    if(value!=null)node.textContent=value;
    if(cls)node.className=cls;
    return node;
  };
  const cellRow=fields=>{
    const row=make("tr");
    fields.forEach(x=>row.append(make("td",typeof x==="string"?x:fmt(x))));
    return row;
  };
  const value=(id,max)=>{
    const raw=ui(id).value;
    if(!/^\d{1,7}$/.test(raw)||Number(raw)>max)throw Error("Enter a whole number between 0 and "+fmt(max)+".");
    return Number(raw);
  };
  let engine,current,saved,pair=false,selected="manifest";
  function trace(phase){
    if(pair)return data["tie.txt"];
    if(phase===200)return data["mixed.txt"];
    return ["0 2","0 0",phase*1000+" 1","1000000 0","1000000 2",(1000000+phase*1000)+" 1"].join("\n");
  }
  function selectFile(name){
    selected=name;
    const manifest=name==="manifest";
    const path=manifest?"events/"+(pair?"overload":"mixed")+".cws":"programs/"+name+".cw";
    ui("fileName").textContent=path;
    ui("openSource").href=manifest?"https://github.com/Ox24/clockwing/blob/main/"+path:"editor.html?example="+name;
    ui("openSource").textContent=manifest?"View original ↗":"Open in editor →";
    ClockwingSyntax.draw(ui("listing"),manifest?current?.manifest||data[path.slice(7)]:programs[name].source);
    ui("listing").scrollTop=0;
    for(const btn of buttons("file")){
      btn.hidden=pair&&btn.dataset.file==="frames";
      btn.setAttribute("aria-pressed",String(name===btn.dataset.file));
    }
  }
  function plan(){
    const setup=value("setup",9999999),phase=pair?0:value("phase",999);
    const manifest=data[pair?"overload.cws":"mixed.cws"].replace(/^mixed \d+/,"mixed "+setup);
    const files={};
    for(const name of pair?["center","stream"]:["center","frames","stream"])
      files["../programs/"+name+".cw"]=programs[name].source;
    for(const name of pair?["slow.host"]:["events.host","offset.host","sporadic.host"])
      files[name]=data[name].replace("phase 200","phase "+phase);
    return {setup,phase,manifest,files};
  }
  function showInputs(){
    const boxes=Object.entries(current.files).filter(([name])=>name.endsWith(".host")).map(([name,body])=>{
      const box=make("div",null,"source"),pre=make("pre",null,"tokens");
      ClockwingSyntax.draw(pre,body);
      pre.tabIndex=0;
      box.append(make("div",name,"filebar"),pre);
      return box;
    });
    ui("inputs").replaceChildren(...boxes);
  }
  function proposal(text,negative){
    const [report,...lines]=text.split("\0");
    const jobs=lines.map((row,i)=>{
      const fields=row.split("\t"),[name,source,profile]=fields,hex=fields.at(-1);
      const expected=(pair?["center","stream"]:["center","frames","stream"])[i];
      if(source!=="../programs/"+expected+".cw"||!(profile in current.files)||
          !/^0061736d(?:[a-f0-9]{2})+$/.test(hex))throw Error("Unexpected compiler file list.");
      const bytes=Uint8Array.from(hex.match(/../g),b=>parseInt(b,16));
      if(negative)return {name,bytes};
      const [,period,jitter,window,due]=fields.slice(3,8).map(Number);
      const service=window-jitter,bound=Number(fields[9]),wait=bound-service;
      if(!(service>0 && wait>=0 && wait<=jitter && bound<=due && due<=period))
        throw Error("Inconsistent response bound.");
      return {name,service,wait,bound,due,bytes};
    });
    if(jobs.length!==(pair?2:3))throw Error("Missing guest file.");
    return {report,jobs,negative};
  }
  function decision(title,why,issue){
    ui("verdict").classList.toggle("issue",issue);
    ui("outcome").textContent=title;
    ui("reason").textContent=why;
  }
  function labelFields(rows,id){
    const labels=Array.from(ui(id).closest("table").querySelectorAll("th"),c=>c.textContent);
    for(const row of rows) Array.from(row.cells).forEach((cell,i)=>cell.dataset.field=labels[i]);
  }
  function showBounds(result){
    const rows=[],bars=[];
    for(const [i,j] of result.jobs.entries()){
      rows.push(cellRow([i+" · "+j.name,j.service,j.wait,j.bound,j.due,j.due-j.bound]));
      const bar=make("div",null,"bar");
      for(const field of ["wait","service"]){
        const part=make("span",null,field);
        part.style.width=100*j[field]/j.due+"%";
        bar.append(part);
      }
      bars.push(make("span",j.name),bar,make("span",(100*j.bound/j.due).toFixed(1)+"%"));
    }
    ui("shares").replaceChildren(...bars);
    labelFields(rows,"bounds");
    ui("bounds").replaceChildren(...rows);
    ui("admitted").hidden=false;
  }
  function commands(negative) {
    const file=pair?"overload":"mixed",arrivals=pair?"tie":"mixed";
    const manifest="trial/events/"+file+".cws",trace="trial/events/"+arrivals+".txt";
    const claim=negative?" --witness "+trace:"";
    ui("commands").textContent=[
      ...(negative?[]:["clockwing mixed "+manifest+" --simulate "+trace]),
      "clockwing mixed "+manifest+claim+" --check trial/generated",
      "python tools/review_system.py --mixed "+manifest+" trial/generated"+claim
    ].join("\n");
    ui("recipe").textContent="Extract the ZIP into a new trial directory under a trusted native kit. Run these commands from the kit root. The browser has not run Lean.";
    ui("commands").hidden=false;
  }
  function clearReplay(){
    saved=null;
    ui("archive").disabled=true;
    ui("saved").textContent="";
    ui("timeline").replaceChildren();
    ui("lateDetail").hidden=ui("records").hidden=ui("commands").hidden=true;
    ui("traceStatus").classList.remove("issue");
    ui("recipe").textContent="Resolve the admission or trace error before exporting proof inputs.";
  }
  function showWitness(result,input){
    const data=proposal(result.text,true);
    const report=data.report.split("\n");
    decision("Deadline miss demonstrated",report[1].replace(/\d{4,}/g,x=>fmt(BigInt(x))),true);
    ui("traceStatus").classList.add("issue");
    ui("traceStatus").textContent=report[0];
    const records=input.split("\n").map(row=>row.split("#")[0].trim()).filter(Boolean);
    if(pair&&records.length===2&&records[0].match(/^0\s+1$/)&&records[1].match(/^0\s+0$/)){
      ui("lateDetail").hidden=false;
      ui("dispatches").replaceChildren(...[1,0].map(i=>make("span","Job "+i+" · "+fmt(current.setup)+" ns")));
      ui("lateExplanation").textContent="Dispatch alone consumes "+fmt(2*current.setup)+" ns. Job 0 has a 200,000 ns deadline. No execution time needs to be assumed for this lower bound.";
    }
    ui("claim").textContent="Verify the missed deadline";
    ui("meaning").textContent="Lean checks the original release order and every periodic release due in this prefix. It chooses the allowed dispatch duration on each job and proves that even instantaneous service would be too late. This refutes a guarantee over all permitted schedules.";
    saved={...data,input};
    commands(true);
    ui("archive").disabled=false;
  }
  function replay(){
    clearReplay();
    if(!current)return;
    const input=ui("arrivals").value;
    try{
      if(!current.admitted){
        decision("No guarantee established",current.refusal,true);
        ui("claim").textContent="Why a refusal is inconclusive";
        ui("meaning").textContent="An upper bound can exceed a limit even if no execution attains it. The separate witness check looks for an order that is already late from dispatch alone. Failure to find one proves neither safety nor lateness.";
        const result=engine.witness(current.manifest,current.files,input);
        if(!result.ok)throw Error(result.text);
        showWitness(result,input);
        return;
      }
      const result=engine.mixed(current.manifest,current.files,input);
      if(!result.ok)throw Error(result.text);
      const jobs=current.admitted.jobs;
      const lines=result.text.trimEnd().split("\n").slice(1);
      let longest=0n;
      const rows=lines.map(line=>{
        const values=line.split(/\s+/).map(BigInt);
        if(values.length!==7)throw Error("Unexpected replay output.");
        const [t,i,n,start,end,duration]=values;
        if(duration>longest)longest=duration;
        return cellRow([t,jobs[Number(i)].name,n,start,end,duration]);
      });
      ui("traceStatus").textContent=fmt(lines.length)+" releases · Longest response in this trace "+fmt(longest)+" ns";
      ui("records").hidden=false;
      labelFields(rows,"timeline");
      ui("timeline").replaceChildren(...rows);
      saved={...current.admitted,input,timeline:result.text};
      commands(false);
      ui("archive").disabled=false;
    } catch(e) {
      ui("traceStatus").textContent=e.message;
      ui("traceStatus").classList.add("issue");
    }
  }
  function check(reset){
    current=null;
    clearReplay();
    ui("admitted").hidden=true;
    ui("inputs").replaceChildren();
    ui("report").textContent="";
    ui("traceStatus").textContent="Check the deployment and release trace.";
    ui("claim").textContent="Prove deadlines for every legal order";
    ui("meaning").textContent="Earlier work can only delay a release while it remains unfinished. For each competing job Clockwing charges at most one dispatch and service, further limited by the time left in that job’s response window. Events can arrive at any phase.";
    try {
      current=plan();
      for(const btn of buttons("plan")){
        const [phase,setup]=presets[btn.dataset.plan];
        btn.setAttribute("aria-pressed",String(setup===current.setup&&phase===current.phase&&pair===(btn.dataset.plan==="miss")));
      }
      selectFile(pair&&selected==="frames"?"manifest":selected);
      showInputs();
      if(reset)ui("arrivals").value=trace(current.phase);
      const out=engine.mixed(current.manifest,current.files);
      if(out.ok){
        current.admitted=proposal(out.text,false);
        ui("report").textContent=current.admitted.report;
        const why=pair?"Both response bounds meet the deadlines for every legal arrival order.":
          "All three response bounds meet their deadlines. Three queue positions suffice, counting the running job. Each WebAssembly module uses one fixed memory page.";
        decision("Admitted under the stated assumptions",why,false);
        showBounds(current.admitted);
      }else{
        current.refusal=out.text;
        ui("report").textContent=out.text;
      }
      replay();
    }catch(e){
      current=null;
      ui("listing").textContent="Correct the inputs to regenerate the deployment.";
      ui("report").textContent=e.message;
      decision("Invalid deployment",e.message,true);
    }
  }
  function choose(name){
    pair=name==="miss";
    const [phase,setup]=presets[name];
    ui("phase").disabled=pair;
    ui("phase").parentElement.hidden=pair;
    ui("setup").parentElement.classList.toggle("only-price",pair);
    ui("phase").value=phase;
    ui("setup").value=setup;
    ui("workload").textContent=pair?"Job 0 runs every millisecond. Job 1 can arrive at any time with a minimum gap of 750 µs. Both local timing contracts pass on their own.":
      "Jobs 0 and 1 run every 1,000 µs. Job 2 can arrive at any time, with at least 750 µs between releases. Editing the offset resets the trace.";
    ui("traceName").textContent=pair?"events/tie.txt":"events/mixed.txt";
    ui("directions").textContent=pair?"Both jobs arrive at zero. Reverse their order or change the allowed dispatch duration to check whether dispatch alone forces a miss. A witness has two fields per line, release in nanoseconds and job number.":
      "Enter a release in nanoseconds and a job number on each line. Include every periodic release through the last timestamp, including ties. For an admitted workload, add dispatch and service times or leave them out to use the stated bounds.";
    selected="manifest";
    check(true);
  }
  function archive(){
    if(!saved||!current)return;
    try {
      const {manifest,files}=current;
      const {input,report,negative,jobs,timeline}=saved;
      const script=negative?engine.witness(manifest,files,input,true):engine.mixed(manifest,files,true);
      if(!script.ok)throw Error(script.text);
      const instructions=[
        "Clockwing 0.8.10 · "+(negative?"Deadline counterexample":"Mixed workload"),
        "Research preview. Use simulated I/O only. Run code at your own risk.",
        "The browser generated a proposal. It did not execute Lean or measure hardware.",
        "Use a trusted CLI and fixed reviewer. Never run downloaded proof scripts.",
        ui("recipe").textContent,"",ui("commands").textContent,""
      ].join("\n");
      const bytes=ClockwingEvidence.zip([
        ["README.txt",instructions],
        [pair?"events/overload.cws":"events/mixed.cws",manifest],
        [pair?"events/tie.txt":"events/mixed.txt",input],
        ...Object.entries(files).map(([name,text])=>[name.startsWith("../programs/")?name.slice(3):"events/"+name,text]),
        ...(negative?[]:[["timeline.txt",timeline]]),
        [negative?"generated/Miss.lean":"generated/System.lean",script.text],
        [negative?"generated/miss.txt":"generated/schedule.txt",report],
        ...jobs.map((j,i)=>["generated/task-"+i+".wasm",j.bytes])
      ]);
      const a=document.createElement("a");
      a.download=negative?"clockwing-miss.zip":"clockwing-mixed.zip";
      a.href=URL.createObjectURL(new Blob([bytes],{type:"application/zip"}));
      a.click();
      setTimeout(()=>URL.revokeObjectURL(a.href),10000);
      ui("saved").classList.remove("issue");
      ui("saved").textContent="Proof inputs prepared. Run the independent checks below.";
    }catch(e){
      ui("saved").textContent=e.message;
      ui("saved").classList.add("issue");
    }
  }
  async function init(){
    engine=await loadEngine();
    for(const btn of buttons("plan")){
      btn.disabled=false;
      btn.onclick=()=>choose(btn.dataset.plan);
    }
    for(const btn of buttons("file")){
      btn.disabled=false;
      btn.onclick=()=>selectFile(btn.dataset.file);
    }
    for(const id of ["setup","arrivals","reset","reverse"])ui(id).disabled=false;
    ui("setup").oninput=()=>check(false);
    ui("phase").oninput=()=>check(true);
    ui("arrivals").oninput=replay;
    ui("reset").onclick=()=>check(true);
    ui("reverse").onclick=()=>{
      const rows=ui("arrivals").value.split("\n");
      let previous=null;
      for(const [i,line] of rows.entries()){
        const raw=line.split("#")[0].trim();
        if(!raw)continue;
        const t=raw.split(/\s+/)[0];
        if(previous&&previous.t===t){
          [rows[previous.i],rows[i]]=[rows[i],rows[previous.i]];
          ui("arrivals").value=rows.join("\n");
          replay();
          return;
        }
        previous={t,i};
      }
      ui("traceStatus").textContent="No simultaneous releases to reverse.";
    };
    ui("archive").onclick=archive;
    const name=new URLSearchParams(location.search).get("case");
    choose(Object.hasOwn(presets,name)?name:"base");
  }
  init().catch(e=>{
    decision("Compiler unavailable",e.message,true);
  });
})();
