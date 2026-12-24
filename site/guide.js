"use strict";
// Keep links to the original studies, including saved guard scenarios.
function visitStudy(){
  if(["#guard","#timing","#wasm","#routes"].includes(location.hash)){
    location.replace("studies.html"+location.search+location.hash);
    return true;
  }
  return false;
}
window.addEventListener("hashchange",visitStudy);
function showGuide({examples,evaluate}){
  const task=examples.find(e=>e.name==="thermal");
  const source=task.source.replace(/^#.*$/gm,"").replace(/\n+/g,"\n").trim();
  if(source!==byId("thermalSource").textContent.replace(/\n+/g,"\n").trim())throw Error("Thermal source mismatch");
  function connect(key,initial,run){
    const choices=[...document.querySelectorAll("[data-"+key+"]")];
    function set(value){
      choices.forEach(b=>b.setAttribute("aria-pressed",String(b.dataset[key]===value)));
      run(value);
    }
    for(const button of choices){
      button.disabled=false;
      button.onclick=()=>set(button.dataset[key]);
    }
    set(initial);
  }
  const merge=examples.find(e=>e.name==="merge");
  const block=/^block Confirm\n[\s\S]+?\nend$/m.exec(merge.source);
  if(!block||byId("blockSource").textContent!==block[0])throw Error("Block example mismatch");
  connect("interlock","on",value=>{
    const checked=value==="on";
    const code=mergeVariant(merge.source,value);
    const result=evaluate(1,code);
    byId("binding").textContent=checked?"east = east && clear":"east = east";
    const label=byId("callResult"),reason=byId("callWhy");
    label.className=result.ok?"pass":"fail";
    if(result.ok){
      label.textContent="Both calls satisfy the contract";
      reason.textContent=result.text.split("\n").slice(1,3).join(" · ")+". The selector can grant at most one request.";
    }else{
      const path=/line (\d+) in (Merge\.line\.e) /.exec(result.text);
      label.textContent=path?"Counterexample in "+path[2]:"Property unconfirmed";
      reason.textContent=path?"On the first release, west = 0, east = 1 and clear = 0 violate the precondition on line "+path[1]+". The east request reaches the block without clearance.":result.text;
    }
    byId("callLink").href="lab.html?task=merge&interlock="+value;
  });
  connect("threshold","65",value=>{
    const code=thermalVariant(task.source,{threshold:value});
    const result=evaluate(1,code);
    byId("fanClaim").textContent=code.split("\n").find(s=>s.startsWith("ensures "));
    const title=byId("fanResult"), why=byId("fanWhy");
    title.className=result.ok?"pass":"fail";
    if(result.ok){
      title.textContent="Property holds for all reachable states";
      why.textContent=result.text.split("\n").slice(1).join(" · ")+". The checker enumerated the complete input range at every reachable state.";
    }else{
      const first=/input trace \[\[(-?\d+)\]\]/.exec(result.text);
      title.textContent=first?"Counterexample at "+first[1]+" degrees":"Property unconfirmed";
      why.textContent=first?"From the initial off state, a reading of "+first[1]+" leaves the fan off. The new postcondition requires it to be on.":result.text;
    }
    byId("fanLink").href="lab.html?task=thermal&threshold="+value;
  });
  const temperature=byId("caseTemp"), previous=byId("oldFan");
  temperature.disabled=false;
  previous.disabled=false;
  let specification="";
  function showAssignments(){
    const sample=temperature.value+","+previous.value;
    const table=evaluate(30,specification,sample);
    if(!table.ok)throw Error(table.text);
    const [header,...cells]=table.text.trim().split("\n");
    if(header!=="status\tfan\tnext on"||cells.length!==4)throw Error("Unexpected contract table");
    byId("tempNow").textContent=temperature.value+" °C";
    let count=0;
    const rows=cells.map(record=>{
      const [status,...values]=record.split("\t"),row=document.createElement("tr");
      for(const field of values){
        const td=document.createElement("td");
        td.textContent=field==="1"?"On":"Off";
        row.appendChild(td);
      }
      const result=document.createElement("td");
      if(status==="program"||status==="permitted"){
        count++;
        row.className=status;
        result.textContent=status==="program"?"Program":"Permitted";
      }else{
        const line=Number(status.match(/\d+$/)?.[0]);
        const before=specification.split("\n").slice(0,line);
        const clause=before.filter(s=>s.startsWith("ensures ")).length;
        if(!clause)throw Error("Unexpected constraint");
        result.textContent="Excluded by "+clause;
      }
      row.appendChild(result);
      return row;
    });
    byId("permittedRows").replaceChildren(...rows);
    byId("subsetCount").textContent=count+" of 4 assignments allowed at "+temperature.value+" °C";
  }
  temperature.oninput=previous.onchange=showAssignments;
  connect("clauses","1",n=>{
    specification=fanSpecification(task.source,n);
    [...byId("clauseList").children].forEach((li,i)=>{
      li.hidden=i>=Number(n);
    });
    byId("specEdit").href="lab.html?task=thermal&clauses="+n;
    const outputs=evaluate(28,specification), all=evaluate(29,specification);
    if(!outputs.ok||!all.ok)throw Error("Contract review failed");
    const unique=r=>r.text.startsWith("The contract determines");
    byId("allCases").textContent=unique(all)?
      "Across all 332 input and state combinations, both values are fixed.":
      unique(outputs)?"The output is fixed in all 332 combinations. The next state can still vary.":
      "The contract leaves both the fan command and the next state open for some inputs.";
    showAssignments();
  });
  connect("deadline","200",value=>{
    const code=thermalVariant(task.source,{deadline:value});
    const {ok,text,metrics}=evaluate(0,code,task.profile);
    const [n,,d,,,work,jitter,response]=metrics;
    const title=byId("boundResult");
    byId("fanHeader").textContent=code.split("\n").find(s=>s.startsWith("task "));
    title.className=ok?"pass":"fail";
    if(Number.isFinite(response)){
      title.textContent=(ok?"Admitted under assumptions":"Rejected")+" · "+response+" µs "+(ok?"≤":">")+" "+d+" µs";
      byId("boundWhy").textContent=jitter+" µs release delay + "+work+" µs work for "+n+" instructions. "+
        (!ok?"The worst-case bound exceeds the deadline by "+(response-d)+" µs. This profile cannot guarantee timely handoff.":
         d===response?"Completion at the deadline is allowed. No additional delay is covered.":
         "The worst-case bound leaves "+(d-response)+" µs before the deadline.");
    }else{
      title.textContent="No response bound";
      byId("boundWhy").textContent=text;
    }
    byId("boundLink").href="lab.html?task=thermal&deadline="+value;
  });
}
if(!visitStudy()){
  const copy=byId("copyProof");
  copy.disabled=false;
  copy.onclick=async()=>{
    const script=byId("proofScript");
    try{
      await navigator.clipboard.writeText(script.textContent);
      copy.textContent="Copied";
    }catch{
      const range=document.createRange(),selection=getSelection();
      range.selectNodeContents(script);selection.removeAllRanges();selection.addRange(range);
      copy.textContent="Selected for copying";
    }
    setTimeout(()=>copy.textContent="Copy commands",2400);
  };
  loadEngine().then(showGuide).catch(()=>{
    for(const id of ["fanResult","boundResult","callResult","subsetCount"])byId(id).textContent="Compiler unavailable. Reload the page or open the offline kit.";
  });
}
