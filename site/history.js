"use strict";
(() => {
  const ui = byId;
  const {trend, restart, host} = window.ClockwingPrograms;
  const {checked} = ClockwingRun;
  const files = Object.fromEntries(Object.entries(trend).filter(([k])=>/\.(cw|host)$/.test(k)));
  const source = trend["difference.cw"];
  const route = trend["trend.route"];
  const number = n=>Number(n).toLocaleString("en-US");
  const names = ["Unknown","Stable","Falling","Rising"];
  const delta = n=>n<0 ? "−"+(-n) : n>0 ? "+"+n : "0";
  let engine, depth=1, limit=1978, trial, baseline, loss, report;
  const choose=(key,value)=>{
    for (const b of document.querySelectorAll("[data-"+key+"]"))
      b.setAttribute("aria-pressed",String(Number(b.dataset[key])===value));
  };
  function archiveState() {
    ui("archive").disabled=!(depth===1 && limit===1978 && baseline && trial && loss && report);
    ui("saved").textContent=ui("archive").disabled?
      "Select history 1 and 1,978 µs to export the admitted route.":"";
    ui("saved").classList.remove("issue");
    const base=ui("archive").disabled?"projects/trend/":"trial/";
    ui("commands").textContent=[
      ...["observe","difference","classify"].map(k=>"clockwing verify "+base+k+".cw"),
      "clockwing route "+base+"trend.route --check "+base+"generated/Route.lean",
      ...["first","second","lost"].map(k=>"clockwing route "+base+"trend.route --lineage "+base+k+".trace")
    ].join("\n");
    ui("recipe").textContent=ui("archive").disabled?
      "Check the original project in a trusted native kit with these commands.":
      "Extract the archive to a new directory called trial inside a trusted native kit. Run these commands from the kit root with a trusted compiler, Lean and Z3. Never execute proof scripts from an untrusted archive.";
  }
  function contract(value) {
    depth=value;
    choose("depth",value);
    const code=source.replace("history 1","history "+value);
    ClockwingSyntax.draw(ui("listing"),code.trimEnd(),3);
    const result=engine.evaluate(32,code);
    ui("clause").classList.toggle("issue",!result.ok);
    ui("clause").textContent=result.ok?
      "Compiler check passed. The current and previous arguments determine the result on successful calls.":
      result.text.trim();
    if(result.ok !== (value===1))throw Error("Unexpected contract decision. "+result.text);
    archiveState();
  }
  function bound(value) {
    limit=value;
    choose("limit",value);
    const edited=route.replace("1978",String(value));
    ClockwingSyntax.draw(ui("manifest"),edited.trimEnd(),5);
    const decision=engine.route(edited,files);
    report=decision.ok?decision.text:null;
    ui("report").textContent=decision.text.trimEnd();
    ui("admission").classList.toggle("issue",!decision.ok);
    ui("verdict").textContent=decision.ok?"Admitted under the route assumptions":"History limit exceeded";
    ui("reason").textContent=decision.ok?
      "The receiver meets both limits. At job 2 the earlier sample reaches 1,978 µs, exactly the declared maximum.":
      decision.text.trim();
    if(decision.ok !== (value===1978) || (!decision.ok&&!decision.text.includes("HISTORY")))
      throw Error("Unexpected route decision. "+decision.text);
    archiveState();
  }
  function replay(input) {
    const csv=checked(engine.route(route,files,"lineage",input));
    const [header,...lines]=csv.trimEnd().split("\n");
    const fields=header.split(",");
    const rows=lines.map(line=>{
      const values=line.split(",");
      if(values.length!==fields.length)throw Error("Incomplete trace");
      return Object.fromEntries(fields.map((f,i)=>[f,values[i]]));
    });
    function row(name,i) {
      const job=rows.find(r=>r.node===name&&Number(r.job)===i);
      if(!job)throw Error("Missing "+name+" job "+i);
      return job;
    }
    return {csv,input,row};
  }
  function example(prefix,run) {
    const result=run.row("classify",2);
    const middle=run.row("difference",Number(result.received));
    const earlier=run.row("observe",Number(result.oldest_input));
    const current=run.row("observe",Number(result.newest_input));
    if([result,middle,earlier,current].some(r=>r.status!=="Ok"))throw Error("Unexpected fault during comparison");
    ui(prefix+"Prev").textContent=earlier.output;
    ui(prefix+"New").textContent=current.output;
    ui(prefix+"Diff").textContent=delta(Number(middle.output));
    ui(prefix+"Out").textContent=names[result.output];
    return {result,earlier,current};
  }
  function compare(value) {
    if(!Number.isInteger(value)||value<0||value>255)throw Error("Sample must be a byte");
    choose("byte",value);
    ui("older").value=value;
    ui("value").textContent=String(value);
    const lines=trend["second.trace"].split("\n");
    lines[1]=String(value);
    baseline=replay(trend["first.trace"]);
    trial=replay(lines.join("\n"));
    const first=example("a",baseline);
    const {result,earlier,current}=example("b",trial);
    ui("trace").textContent=trial.csv.trimEnd();
    ui("handoff").textContent=number(result.handoff_us);
    ui("contrast").textContent=first.result.output===result.output?
      (value===0?"Both input files are identical. Both runs report a rise.":
       "Both runs report a rise. The change in run B still exceeds 12."):
      "The latest byte is "+current.output+" in both runs. Changing the earlier byte from 0 to "+value+
      " changes the result from "+names[first.result.output]+" to "+names[result.output]+".";
    for (const [id,age] of [["previous",result.oldest_age_us],["current",result.newest_age_us]]) {
      ui(id).querySelector("b").textContent=number(age)+" µs";
      ui(id).querySelector("i").style.width=(100*Number(age)/Number(result.oldest_age_us))+"%";
    }
    ui("equation").textContent="Earlier sample age is "+number(result.handoff_us)+" − "+number(earlier.read_us)+
      " = "+number(result.oldest_age_us)+" µs. Latest sample age is "+number(result.handoff_us)+" − "+
      number(current.read_us)+" = "+number(result.newest_age_us)+" µs.";
    archiveState();
  }
  function recovery() {
    loss=replay(trend["lost.trace"]);
    const selected=[loss.row("difference",4),loss.row("classify",3),
                    loss.row("difference",5),loss.row("classify",4)];
    ui("recovery").replaceChildren(...selected.map(r=>{
      const tr=document.createElement("tr"), name=document.createElement("th");
      name.scope="row";name.textContent=r.node;tr.append(name);
      for(const field of [r.job,r.status,r.node==="classify"?names[r.output]:r.output,
                          r.oldest_input==="-"?"—":r.oldest_input]) {
        const td=document.createElement("td");
        td.textContent=field;tr.append(td);
      }
      return tr;
    }));
    ui("lossLabel").textContent="Replayed lost.trace · job numbers start at zero";
    const run=ClockwingRun.play(engine,restart.source,host,restart.calls.join("\n"));
    ui("restart").textContent=run.summary;
    ui("restartStatus").textContent=run.statuses.length+" WebAssembly calls matched";
  }
  function archive() {
    if(ui("archive").disabled)return;
    const script=checked(engine.route(route,files,"certificate"));
    const readme=[
      "Clockwing 0.8.10 · History contracts and data age",
      "Research preview. Use simulated I/O only. Run code at your own risk.",
      "The browser generated a proposal. It did not run Lean or measure hardware.",
      "The compiler checks the original files. The route theorem covers the resulting model.",
      "The CSV files are diagnostic traces. Compare them with the three --lineage outputs.",
      ui("recipe").textContent,"",ui("commands").textContent,""
    ].join("\n");
    const bytes=ClockwingEvidence.zip([
      ["README.txt",readme],...Object.entries(files),
      ["trend.route",route],["generated/Route.lean",script],["generated/report.txt",report],
      ...[["first",baseline],["second",trial],["lost",loss]].flatMap(([name,run])=>
        [[name+".trace",run.input],["generated/"+name+".csv",run.csv]])
    ]);
    const a=document.createElement("a");
    a.download="clockwing-history.zip";
    a.href=URL.createObjectURL(new Blob([bytes],{type:"application/zip"}));
    a.click();
    setTimeout(()=>URL.revokeObjectURL(a.href),10000);
    ui("saved").textContent="Prepared inputs for the selected runs. Check them with the commands below.";
  }
  function fail(e) {
    for(const element of document.querySelectorAll("main button,main input"))element.disabled=true;
    ui("failure").textContent="Interactive check unavailable. "+e.message+" Reload the page or use the native kit.";
    ui("saved").textContent=ui("failure").textContent;
    ui("saved").classList.add("issue");
  }
  function attempt(fn) {
    return ()=>{try{fn()}catch(e){fail(e)}};
  }
  async function main() {
    engine=await loadEngine();
    const params=new URLSearchParams(location.search);
    const value=(key,allowed,defaultValue)=>{
      const raw=params.get(key);
      return raw!==null&&/^\d{1,4}$/.test(raw)&&allowed(Number(raw))?Number(raw):defaultValue;
    };
    recovery();
    contract(value("history",n=>n===0||n===1,1));
    compare(value("byte",n=>n<=255,255));
    bound(value("limit",n=>n===1978||n===1977,1978));
    for (const [key,fn] of [["depth",contract],["byte",compare],["limit",bound]]) {
      for (const b of document.querySelectorAll("[data-"+key+"]")) {
        b.onclick=attempt(()=>fn(Number(b.dataset[key])));
        b.disabled=false;
      }
    }
    ui("older").oninput=attempt(()=>compare(Number(ui("older").value)));
    ui("older").disabled=false;
    ui("archive").onclick=attempt(archive);
  }
  main().catch(fail);
})();
