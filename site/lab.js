"use strict";
const labels={
  diverter:["Diverter · distributed PAC","Receive two consecutive good samples before diverting. Run the trace to see a repeated generation, a stale sample and a late handoff."],
  level:["Level · low-pass filter","Filter an integer measurement. Try changing the divisor from 4 to 3, then check the inferred range."],
  thermal:["Thermal · hysteresis","Switch a fan on at 65 and off at 55. The state between those temperatures depends on the previous scan."],
  envelope:["Envelope · peak detector","Track the magnitude of signed samples with a fixed decay. The trace starts at the smallest signed 16-bit value."],
  limit:["Limit · contracts","Clip a command to a pair of limits. A reversed pair fails the precondition and selects the fallback."]
};
const files=["source","profile","trace","bus"];
const values=()=>["source","profile",current==="bus"?"bus":"trace"].map(k=>byId(k).value);
const options=new URLSearchParams(location.search);
const example=byId("example");
let current="source";
function selectFile(name){
  current=name;
  for(const k of files)byId(k).hidden=k!==name;
  document.querySelectorAll("[data-file]").forEach(b=>b.setAttribute("aria-pressed",String(name===b.dataset.file)));
  byId("filename").textContent=example.value+"."+({source:"cw",profile:"host",trace:"trace",bus:"bus"}[name]);
  byId("run").textContent=name==="bus"?"Run capture":"Run trace";
  byId("context").textContent=name==="bus"?
    "Replay a sensor and an axis controller. Change 0001 to 0011 on cycle 2 and run the capture. The blocked bit should change the command byte from 85 to 89.":labels[example.value][1];
}
function save(name,data){
  const link=document.createElement("a");
  const binary=data instanceof Uint8Array;
  link.href=URL.createObjectURL(new Blob([binary?data:data.trimEnd()+"\n"],{type:binary?"application/wasm":"text/plain;charset=utf-8"}));
  link.download=name;link.click();setTimeout(()=>URL.revokeObjectURL(link.href),1000);
}
function report(status,style,text,hint){
  byId("rows").hidden=true;
  byId("report").hidden=false;
  byId("status").className=style;
  byId("status").textContent=status;
  byId("report").textContent=text.trimEnd();
  byId("hint").textContent=hint;
}
function showTrace(text){
  const rows=text.trimEnd().split("\n");
  if(rows.length>101)return;
  const table=document.createElement("table");
  table.setAttribute("aria-label","Scan results");
  rows.forEach((row,i)=>{
    const tr=table.insertRow();
    row.split(" ").forEach((value,k)=>{
      const cell=document.createElement(i===0?"th":"td");
      if(i===0)cell.scope="col";
      if(i&&k===1)cell.className=value==="Ok"?"ok":"fault";
      cell.textContent=value;
      tr.appendChild(cell);
    });
  });
  byId("rows").replaceChildren(table);
  byId("report").hidden=true;
  byId("rows").hidden=false;
}
loadEngine().then(({examples,evaluate})=>{
  for(const item of examples)example.add(new Option(labels[item.name][0],item.name));
  example.value=examples.some(item=>item.name===options.get("task"))?options.get("task"):"diverter";
  function act(mode){
    const {ok,text}=evaluate(mode===10?9:mode,...values());
    if(!ok){
      report(text.startsWith("INCONCLUSIVE")?"Search limit reached":"Check failed","fail",text,
        text.startsWith("INCONCLUSIVE")?"Use the solver queries for a larger domain.":"Inspect the source, host assumptions and trace format.");
    }else if(mode===0){
      report("Timing fits the profile","pass",text,"The bounds depend on this host model. Use Run trace to exercise the runtime guards.");
    }else if(mode===5||mode===8){
      const faults=text.trim().split("\n").slice(1).filter(row=>row.split(" ")[1]!=="Ok").length;
      report(faults?faults+" rejected scan"+(faults===1?"":"s"):"All scans accepted",faults?"fail":"pass",text,
        mode===8?"Packed output in hex. A rejected scan applies the fallback while preserving unrelated bits.":"Rejected scans select the fallback. State columns start with @.");
      showTrace(text);
    }else if(mode===1){
      report("Reachable states checked","pass",text,"All reachable states had at least one permitted input. The explorer uses valid zero-time snapshots.");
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
          bytes.length.toLocaleString()+" module bytes\nOne private 64 KiB memory page\nNo loops, calls, imports or memory growth\n\nPath bound in counted operations\n"+
          stats.functions.begin.path_bound+" begin + "+stats.functions.finish.path_bound+" finish = "+stats.scan_path_bound+" per scan\n"+
          stats.full_transfer_path_bound.toLocaleString()+" with all 128 input and output bytes",
          mode===10?"Check the saved file with Lean. Counts exclude else and end delimiters, host calls and engine overhead.":"These counts do not measure elapsed time. Download the Wasm path bound to check the proof with Lean.");
      }catch(err){
        report("Module validation failed","fail",err.message,"Review the program and profile.");
      }
    }else{
      const names={2:"scan.smt2",3:"Scan.lean",4:"listing.txt",6:"Timing.lean",7:"task.rs"};
      save(names[mode],text);
      report("Generated "+names[mode],"pass",text,
        "Generation alone does not verify a file. See the checking instructions below.");
    }
  }
  function load(preservePhase){
    const item=examples.find(e=>e.name===example.value);
    files.forEach(k=>byId(k).value=item[k]||"");
    document.querySelector("[data-file=bus]").hidden=!item.bus;
    if(preservePhase&&item.name==="diverter")byId("profile").value=retime(item.profile,Object.fromEntries(options));
    const capture=preservePhase&&item.bus&&options.get("file")==="bus";
    const claim=!capture&&preservePhase&&item.name==="diverter"&&["never","ready"].includes(options.get("claim"));
    if(claim)byId("source").value=chooseClaim(item.source,options.get("claim")==="never");
    selectFile(capture?"bus":"source");act(capture?8:claim?1:0);
    if(claim)byId("context").textContent="The explorer has checked the assertion at the end of the program. Edit it and explore again, or reset the example.";
  }
  for(const id of ["example","save","reset","check","prove","run","export"])byId(id).disabled=false;
  document.querySelectorAll("[data-file]").forEach(b=>b.onclick=()=>selectFile(b.dataset.file));
  example.onchange=()=>load(false);
  byId("reset").onclick=()=>load(false);
  byId("save").onclick=()=>save(byId("filename").textContent,byId(current).value);
  byId("check").onclick=()=>act(0);
  byId("run").onclick=()=>act(current==="bus"?8:5);
  byId("prove").onclick=()=>act(1);
  byId("export").onclick=()=>act(Number(byId("artifact").value));
  files.forEach(k=>byId(k).oninput=()=>report("Edited","", "Run a check to update this result.",""));
  load(true);
}).catch(()=>{
  byId("context").textContent="The compiler could not load.";
  report("Compiler unavailable","fail","Reload the page or open the workbench from the offline kit.","");
});
