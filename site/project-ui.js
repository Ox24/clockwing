"use strict";
(()=>{
  const notes={
    control:"Thermal, Merge and Pair share one processor. Edit the manifest, a program or its host profile. Try moving Merge to phase 0 in arbiter.host, then check for conflicting reservations.",
    complete:"This version of Thermal specifies when the fan turns on, when it turns off, the behavior in between and the stored state. Try changing the first threshold in the implementation from 65 to 66.",
    strict:"The fallback for an old reading uses one more guest instruction than the normal result. The contract still covers every response. Increase exit from 4720 to 4721 to see which bound fails.",
    late:"This target adds one nanosecond to the publication path. A stale input can miss the deadline. Change exit to 4720 and check again to see what the processor must guarantee."
  };
  const presets=window.ClockwingProjects, versions=structuredClone(presets);
  const preset=byId("preset"), file=byId("file"), code=byId("code"), button=byId("analyze"), archive=byId("archive");
  const params=new URLSearchParams(location.search);
  const count=n=>n.toLocaleString("en-US");
  let current,active,engine;
  const title=byId("verdict"), reason=byId("reason"), report=byId("report"), results=byId("results");
  function summary(text,detail,cls=""){
    title.textContent=text;
    reason.textContent=detail;
    title.className=cls;
    archive.disabled=true;
    results.replaceChildren();
    byId("saved").textContent="";
    report.textContent=detail;
  }
  function showFile(){
    const text=file.value==="manifest"?active.manifest:active.files[file.value];
    code.value=text;
    code.scrollTop=0;
    byId("measure").textContent=count(new TextEncoder().encode(text).length)+" bytes";
    byId("resetFile").disabled=false;
  }
  function edited(){
    if(file.value==="manifest")active.manifest=code.value;
    else active.files[file.value]=code.value;
    byId("measure").textContent=count(new TextEncoder().encode(code.value).length)+" bytes";
    summary("Changes pending","Check the edited project to refresh the schedule and prepare verification files.");
  }
  function describe(job,i){
    const row=document.createElement("div"),head=document.createElement("div");
    row.className="job";head.className="job-head";
    const source=document.createElement("button"), bound=document.createElement("strong");
    source.textContent=job.name;
    source.title="Edit "+job.source;
    source.addEventListener("click",()=>{file.value=job.source;showFile();code.focus()});
    const metric=document.createElement("p"), check=document.createElement("p");
    bound.textContent=count(job.response)+" ≤ "+count(job.deadline)+" ns";
    metric.textContent="Phase "+count(job.phase)+" ns  ·  Margin "+count(job.deadline-job.response)+" ns";
    check.textContent=job.review==="exhaustive"?job.text.split("\n").slice(1,3).join("  ·  "):
      job.review==="inconclusive"?"Exploration stopped at 50,000 transitions. Check with Lean.":job.text;
    if(job.review==="failed")check.className="fail";
    head.append(source,bound);row.append(head,metric,check);results.append(row);
    report.textContent+="\n\nProgram "+i+" · "+job.source+"\n"+job.text;
  }
  function run(){
    if(!engine)return;
    try{
      const data=ClockwingProject.analyze(engine,active);
      if(!data.jobs.length){
        summary("Project rejected",data.report,"fail");
        return;
      }
      if(!data.ok)summary("Contract violation","A reachable counterexample is shown below. Correct the program before export.","fail");
      else summary("Deadline bounds hold under assumptions",
        (data.explored?"Exploration completed.":"Some programs need symbolic verification.")+
        " Compare the response bound with the deadline for each task. The proof still needs Lean.","pass");
      report.textContent=data.report;
      data.jobs.forEach(describe);
      archive.disabled=!data.ok;
    }catch(error){summary("Could not check the project",error.message,"fail")}
  }
  function load(name,selected){
    preset.value=name;current=name;active=versions[name];
    byId("description").textContent=notes[name];
    const manifest=new Option(name+".cws","manifest");
    file.replaceChildren(manifest,...Object.keys(active.files).map(n=>new Option(n,n)));
    file.value=Object.hasOwn(active.files,selected)?selected:"manifest";
    file.disabled=false;
    code.disabled=false;
    showFile();
    run();
  }
  code.addEventListener("input",edited);
  code.addEventListener("keydown",event=>{
    if(event.key==="Enter"&&(event.ctrlKey||event.metaKey)){
      event.preventDefault();run();
    }
  });
  byId("resetFile").onclick=()=>{
    code.value=file.value==="manifest"?presets[current].manifest:presets[current].files[file.value];
    edited();showFile();run();
  };
  file.addEventListener("change",showFile);
  preset.addEventListener("change",()=>load(preset.value));
  button.onclick=run;
  archive.onclick=()=>{
    const saved=byId("saved");
    try{
      const data=ClockwingProject.archive(engine,active,ClockwingEvidence);
      const url=URL.createObjectURL(new Blob([data],{type:"application/zip"}));
      const link=document.createElement("a");
      link.href=url;link.download="clockwing-"+current+"-project.zip";
      document.body.append(link);link.click();link.remove();
      setTimeout(()=>URL.revokeObjectURL(url),30000);
      saved.textContent="ZIP prepared · "+count(data.length)+" bytes";
    }catch(error){saved.textContent=error.message}
  };
  for(const copy of document.querySelectorAll("button[data-copy]")){
    copy.onclick=async()=>{
      const element=byId(copy.dataset.copy);
      try{await navigator.clipboard.writeText(element.textContent);copy.textContent="Copied"}
      catch{
        const range=document.createRange(),selection=getSelection();
        range.selectNodeContents(element);selection.removeAllRanges();selection.addRange(range);
        copy.textContent="Selected for copying";
      }
      setTimeout(()=>copy.textContent="Copy command",2400);
    };
  }
  const name=Object.hasOwn(presets,params.get("project"))?params.get("project"):"control";
  load(name,params.get("file")||(name==="complete"?"../paper/examples/complete.cw":"manifest"));
  loadEngine().then(e=>{
    engine=e;
    button.disabled=false;
    run();
  }).catch(()=>summary("Compiler unavailable","Reload the page or open the offline kit.","fail"));
})();
