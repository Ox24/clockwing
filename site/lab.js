"use strict";
const labels={
  merge:["Merge · nested blocks","Two stateful Confirm instances feed one arbiter. The caller must pass a clear request. Remove && clear from the east argument and explore states to locate the broken contract."],
  pair:["Pair · independent timers","Two instances share one clock. Each channel needs 2 ms of sustained input and emits a pulse when it qualifies. Replay the trace to compare their state."],
  stereo:["Stereo · dual peak detector","Two copies of the same block process independent signed samples. The input space is large. Use the symbolic proof files below to verify the contracts."],
  rank:["Rank · tracking lost writes","Count the uses of each command separately, starting with zero. Inspect the three diagnostic bits. They repeat after seven uses of the same command."],
  settle:["Settle · delay and edges","Check a 2 ms delay with a 3,115 µs response budget. Run the trace, then lower within to 3114 and check timing again."],
  warm:["Warm · network receiver","Each local job checks the temperature selected from a faster sender. The trace uses local tickets after the upstream generation check."],
  diverter:["Diverter · distributed PAC","Receive two consecutive good samples before diverting. Run the trace to see a repeated generation, a stale sample and a late handoff."],
  level:["Level · low-pass filter","Filter an integer measurement. Try changing the divisor from 4 to 3, then check the inferred range."],
  thermal:["Thermal · hysteresis","Switch a fan on at 65 and off at 55. The state between those temperatures depends on the previous state."],
  envelope:["Envelope · peak detector","Track the magnitude of signed samples with a fixed decay. The trace starts at the smallest signed 16-bit value."],
  limit:["Limit · contracts","Clip a command to a pair of limits. A reversed pair fails the precondition and selects the fallback."]
};
const files=["source","profile","trace","bus","guard"];
const values=()=>["source","profile",["bus","guard"].includes(current)?current:"trace"].map(k=>byId(k).value);
const options=new URLSearchParams(location.search);
const example=byId("example");
let current="source";
function selectFile(name){
  current=name;
  for(const k of files)byId(k).hidden=k!==name;
  document.querySelectorAll("[data-file]").forEach(b=>b.setAttribute("aria-pressed",String(name===b.dataset.file)));
  byId("filename").textContent=example.value+"."+({source:"cw",profile:"host",trace:"trace",bus:"bus",guard:"guard"}[name]);
  byId("run").textContent=name==="bus"?"Run capture":name==="guard"?"Run guard":"Run trace";
  byId("context").textContent=name==="guard"?
    "The guard sees no submission for job 2. At 2,254 µs it selects the fallback. Change 1244 to 1245 to miss the previous cutoff by one tick.":name==="bus"?
    "Replay a sensor and an axis controller. Change 0001 to 0011 on cycle 2 and run the capture. The blocked bit should change the command byte from 85 to 89.":labels[example.value][1];
}
function save(name,data){
  const link=document.createElement("a");
  const binary=data instanceof Uint8Array;
  const kind=name.endsWith(".zip")?"application/zip":binary?"application/wasm":"text/plain;charset=utf-8";
  link.href=URL.createObjectURL(new Blob([binary||/\.(cw|host|trace|guard|bus)$/.test(name)?data:data.trimEnd()+"\n"],{type:kind}));
  link.download=name;link.click();setTimeout(()=>URL.revokeObjectURL(link.href),1000);
}
function report(status,style,text,hint){
  byId("rows").hidden=true;
  byId("report").hidden=false;
  byId("status").className=style;
  byId("status").textContent=status;
  byId("report").textContent=text.trimEnd();
  byId("hint").textContent=hint;
  const jump=byId("location"), position=style==="fail"&&/^line (\d+) in /m.exec(text);
  jump.hidden=!position;
  jump.onclick=()=>{
    if(!position)return;
    const source=byId("source"),lines=source.value.split("\n");
    selectFile("source");
    const i=Number(position[1])-1;
    if(i<0||i>=lines.length)return;
    const offset=lines.slice(0,i).reduce((n,s)=>n+s.length+1,0);
    source.focus();
    source.setSelectionRange(offset,offset+lines[i].length);
    source.scrollTop=Math.max(0,i*parseFloat(getComputedStyle(source).lineHeight)-source.clientHeight/3);
  };
}
function showTrace(text,statusIndex=1){
  const rows=text.trimEnd().split("\n");
  if(rows.length>101)return;
  const table=document.createElement("table");
  const guard=statusIndex===4;
  table.setAttribute("aria-label",guard?"Guard decisions and visible outputs":"Scan results");
  rows.forEach((row,i)=>{
    const tr=table.insertRow();
    const fields=row.split(" ");
    const order=[...fields.keys()];
    const columns=guard?[0,4,...order.slice(8),7,1,2,3,5,6]:order;
    columns.forEach(k=>{
      const value=fields[k];
      const cell=document.createElement(i===0?"th":"td");
      if(i===0)cell.scope="col";
      if(i&&k===statusIndex)cell.className=value==="Ok"?"ok":"fault";
      cell.textContent=value;
      tr.appendChild(cell);
    });
  });
  byId("rows").replaceChildren(table);
  byId("report").hidden=true;
  byId("rows").hidden=false;
}
loadEngine().then(({examples,evaluate})=>{
  const meter=connectMeter(evaluate,values,save,example,options);
  for(const item of examples)example.add(new Option(labels[item.name][0],item.name));
  example.value=examples.some(item=>item.name===options.get("task"))?options.get("task"):"thermal";
  function act(mode){
    const {ok,text}=evaluate(mode===10?9:mode,...values());
    if(!ok){
      report(text.startsWith("INCONCLUSIVE")?"Search limit reached":"Check failed","fail",text,
        text.startsWith("INCONCLUSIVE")?"Use the solver queries for a larger domain.":"Inspect the source, host assumptions and trace format.");
    }else if(mode===0){
      report("Deadline and freshness bounds hold under this profile","pass",text,"The bounds depend on this host model. Use Run trace to exercise the runtime guards.");
    }else if(mode===12){
      const records=text.trim().split("\n").slice(1).map(s=>s.split(" "));
      const first=records.find(r=>r[4]!=="Ok");
      const count=records.filter(r=>r[7]==="1").length;
      report(first?"First stop at "+first[0]+" µs · "+first[4]:"Guard replay complete",first?"fail":"pass",text,
        count+" scheduled publication"+(count===1?"":"s")+". Visible outputs follow the cause. Scroll across for the ticket and event flags. A fault disarms until a supervised restart.");
      showTrace(text,4);
    }else if(mode===5||mode===8){
      const faults=text.trim().split("\n").slice(1).filter(row=>row.split(" ")[1]!=="Ok").length;
      report(faults?faults+" rejected scan"+(faults===1?"":"s"):"All scans accepted",faults?"fail":"pass",text,
        mode===8?"Packed output in hex. A rejected scan applies the fallback while preserving unrelated bits.":"Rejected scans select the fallback. State columns start with @.");
      showTrace(text);
    }else if(mode===28||mode===29){
      const choice=text.startsWith("The contract allows");
      report(choice?"Alternative permitted":"Unique under the contract",choice?"open-choice":"pass",text,
        "Successful reactions only. The command clockwing contract program.cw "+(mode===29?"--state ":"")+"--verify checks the source with Lean and Z3.");
    }else if(mode===1){
      report("Reachable states checked","pass",text,"All reachable states had at least one permitted input. The explorer uses valid zero-time snapshots.");
    }else if(mode===24||mode===25){
      const name=mode===24?"Expansion.lean":"Origin.lean";
      save(name,text);
      report("Generated "+name,"pass",mode===24?
        "Source expansion, state ownership and host admission.":"Source and host bytes, functional contracts and the direct WebAssembly file.",
        "Check the generated proof locally. Download verification files below to keep all inputs together.");
    }else if(mode===15){
      save("Delivery.lean",text);
      const summary=evaluate(16,...values());
      report("Generated Delivery.lean","pass",summary.text,
        "Download direct.wasm with the same editor contents. See the experiment below for the local checking command.");
    }else if(mode===9||mode===10){
      const bytes=Uint8Array.from(text.match(/../g),b=>parseInt(b,16));
      try{
        const stats=inspectController(bytes);
        const file=mode===10?"Module.lean":"direct.wasm";
        if(mode===10){
          const template=evaluate(10,...values());
          if(!template.ok)throw Error(template.text);
          save(file,inspectController(bytes,template.text));
        }else save(file,bytes);
        report("Generated "+file,"pass",
          bytes.length.toLocaleString()+" module bytes\nOne private 64 KiB memory page\nNo loops, calls, imports or memory growth\n\nIndependent bounds in counted operations\n"+
          stats.functions.begin.path_bound+" begin + "+stats.functions.finish.path_bound+" finish = "+stats.scan_path_bound+" per scan\n"+
          stats.full_transfer_path_bound.toLocaleString()+" with all 128 input and output bytes",
          mode===10?"Check the saved file with Lean. Counts exclude else and end delimiters, host calls and engine overhead.":"These counts do not measure elapsed time. Download the Wasm path bound to check the proof with Lean.");
      }catch(err){
        report("Module validation failed","fail",err.message,"Review the program and profile.");
      }
    }else{
      const names={2:"scan.smt2",3:"Scan.lean",4:"listing.txt",6:"Timing.lean",7:"task.rs",11:"guard.v",13:"Guard.lean"};
      save(names[mode],text);
      report("Generated "+names[mode],"pass",text,
        "Generation alone does not verify a file. See the checking instructions below.");
    }
  }
  function load(preservePhase){
    byId("bundleResult").textContent="";
    const item=examples.find(e=>e.name===example.value);
    files.forEach(k=>byId(k).value=item[k]||"");
    byId("limitForm").reset();clearLimits();
    byId("limits").open=preservePhase&&options.get("limits")==="check";
    document.querySelector("[data-file=bus]").hidden=!item.bus;
    document.querySelector("[data-file=guard]").hidden=!item.guard;
    if(preservePhase&&item.name==="diverter")byId("profile").value=retime(item.profile,Object.fromEntries(options));
    const capture=preservePhase&&item.bus&&options.get("file")==="bus";
    const guard=preservePhase&&item.guard&&options.get("file")==="guard";
    const claim=!capture&&!guard&&preservePhase&&item.name==="diverter"&&["never","ready"].includes(options.get("claim"));
    if(claim)byId("source").value=chooseClaim(item.source,options.get("claim")==="never");
    const thermal=preservePhase&&item.name==="thermal";
    const review=thermal&&["1","3","4"].includes(options.get("clauses"));
    const contract=thermal&&!review&&["64","65"].includes(options.get("threshold"));
    if(thermal)byId("source").value=review?fanSpecification(item.source,options.get("clauses")):thermalVariant(item.source,Object.fromEntries(options));
    const interlock=preservePhase&&item.name==="merge"&&["on","off"].includes(options.get("interlock"));
    if(interlock)byId("source").value=mergeVariant(item.source,options.get("interlock"));
    const timed=preservePhase&&item.name==="settle";
    const schedule=timed&&options.get("file")==="trace";
    if(schedule)byId("trace").value=traceText(offsetParams(options));
    if(timed&&!schedule&&options.get("budget")==="3114"){
      byId("source").value=item.source.replace("within 3115","within 3114");
    }
    selectFile(capture?"bus":guard?"guard":schedule?"trace":"source");
    act(review?29:capture?8:guard?12:schedule?5:(claim||contract||interlock)?1:0);
    if(review)byId("context").textContent="Edit the postconditions. Explore states checks the implementation. Check outputs & state tests whether the postconditions determine the whole result.";
    if(timed&&!schedule&&options.get("budget")==="3114")
      byId("context").textContent="The task meets its deadline under this profile. The tighter response budget fails by 1 µs. Restore 3115 and check again.";
    meter.load(preservePhase);
    if(byId("limits").open)checkLimits();
    if(interlock)byId("context").textContent="The east request must have clearance before it reaches Confirm. Compare the caller’s argument with the block precondition on line 7.";
    if(contract)byId("context").textContent="The explorer checked the final postcondition over reachable temperatures and fan states. Edit the threshold, then select Explore states.";
    if(claim)byId("context").textContent="The explorer has checked the assertion at the end of the program. Edit it and explore again, or reset the example.";
  }
  function clearLimits(){byId("limitResult").textContent="";byId("limitResult").className=""}
  function checkLimits(){
    const [source,profile]=values();
    const {ok,text}=evaluate(14,source,profile,byId("gap").value+" "+byId("held").value);
    byId("limitResult").textContent=text.replace(/(\d+) us\b/g,"$1 µs");
    byId("limitResult").className=ok?"pass":"fail";
  }
  byId("limitForm").onsubmit=e=>{e.preventDefault();checkLimits()};
  byId("limitForm").oninput=clearLimits;
  for(const id of ["example","save","reset","check","prove","reviewOutputs","reviewState","run","export","checkLimits"])byId(id).disabled=false;
  document.querySelectorAll("[data-file]").forEach(b=>b.onclick=()=>selectFile(b.dataset.file));
  example.onchange=()=>load(false);
  byId("reset").onclick=()=>load(false);
  byId("save").onclick=()=>save(byId("filename").textContent,byId(current).value);
  byId("check").onclick=()=>{act(0);meter.rebuild()};
  byId("run").onclick=()=>act(current==="bus"?8:current==="guard"?12:5);
  byId("prove").onclick=()=>act(1);
  byId("reviewOutputs").onclick=()=>act(28);
  byId("reviewState").onclick=()=>act(29);
  byId("export").onclick=()=>act(Number(byId("artifact").value));
  byId("bundle").disabled=false;
  byId("bundle").onclick=()=>{
    const result=byId("bundleResult");
    try{
      const data=ClockwingEvidence.bundle(evaluate,byId("source").value,byId("profile").value);
      save(example.value+"-verification.zip",data);
      result.textContent="Saved the current files. Run the local check before relying on any result.";
      result.className="note";
    }catch(error){
      result.textContent="Cannot generate files. "+error.message;
      result.className="note fail";
    }
  };
  files.forEach(k=>byId(k).oninput=()=>{
    if(["source","profile"].includes(k)){clearLimits();meter.invalidate();byId("bundleResult").textContent=""}
    report("Edited","", "Run a check to update this result.","");
  });
  load(true);
}).catch(()=>{
  byId("context").textContent="The compiler could not load.";
  report("Compiler unavailable","fail","Reload the page or open the workbench from the offline kit.","");
});
