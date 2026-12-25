"use strict";
(() => {
  const ui=byId;
  const {rolling,page,host}=window.ClockwingPrograms;
  const {checked}=ClockwingRun;
  const weak=page.replace("{ 1 } else { 0 }","{ 0 } else { 2 }");
  const variants={
    working: [page,"The original preserves the invariant",
      "Four admitted cases cover both values of flip on pages 0 and 1. The two cases starting on page 2 are excluded by the invariant."],
    wrong: [page.replace("else { 0 }","else { 2 }"),"A switch can reach page 2",
      "The first switch commits page 1. The second proposes page 2, fails its check and resets to page 0. Download the program and the two-call test."],
    start: [page.replace("Page = 0;","Page = 2;"),"The initial state violates the invariant",
      "The declaration starts on the reserved page. Clockwing rejects it before any call. A precondition cannot repair a false initial state."],
    weak: [weak,"The declared set is too large for induction",
      "The function stays on page 0. The predicate also allows page 1, from which a switch would use page 2. Neither input can reach page 1 from initialization."],
    tight: [weak.replace("active != 2","active == 0"),"The stronger clause is preserved",
      "The same body keeps page 0 active on either input. It never switches pages. Proving this property leaves the intended switching behavior unspecified."]
  };
  let engine,current,gate=116;
  function choose(key,value){
    for(const b of document.querySelectorAll("[data-"+key+"]"))
      b.setAttribute("aria-pressed",String(b.dataset[key]===String(value)));
  }
  function inspect(key){
    const [src,title,explanation]=variants[key];
    const answer=engine.evaluate(48,src,"select_page");
    const [why,saved,extra]=answer.text.split("\0");
    if(extra!==undefined||answer.ok!==(key==="working"||key==="tight")||
        !!saved!==(key==="wrong")||(key==="start"&&!why.includes("initial state violates"))||
        (key==="weak"&&!why.includes("no successful call history")))
      throw Error("The compiler disagreed with the expected result. "+why);
    if(saved){
      const replay=engine.evaluate(36,src,saved);
      if(replay.ok||!replay.text.includes("Postcondition"))throw Error("The failure did not replay.");
    }
    const start=key==="start";
    const raw=start?"":checked(engine.evaluate(45,src,"select_page(true)\nselect_page(true)"));
    const steps=raw.split("\n").map(row=>row.split("\t"));
    const states=steps.filter(x=>x[2]==="state");
    const replies=steps.filter(x=>x[2]==="commit"||x[2]==="reset");
    if(!start&&(replies.length!==2||states.length!==2))throw Error("Expected two complete calls.");
    const initial=start?"2":states[0][3].split(" = ")[1];
    const labels=start?["—","—"]:replies.map(x=>x[2]==="reset"?"Reset":x[3].split(" = ")[1]);
    choose("variant",key);
    ClockwingSyntax.draw(ui("listing"),src.trimEnd(),start?4:key==="tight"?5:key==="working"?0:8);
    ui("verdict").textContent=title;
    ui("reason").textContent=explanation;
    ui("finding").classList.toggle("issue",!answer.ok);
    ui("path").querySelectorAll("b").forEach((el,i)=>{
      el.textContent=[initial,...labels][i];
      el.classList.toggle("fault",i===0?start:labels[i-1]==="Reset");
    });
    ui("outcome").textContent=start?"No calls run after an invalid initialization.":
        labels[1]==="Reset"?"The second call attempted to write page 2. The state returned to 0.":
        labels[0]==="1"?"Each successful flip alternates the active page.":"Both calls leave page 0 active.";
    ui("explain").textContent=key==="weak"||key==="tight"?explanation:
        "A constant choice can be safe and still violate a requirement to alternate. State that behavior separately with ensures.";
    const rule=src.split("\n").filter(l=>l.includes("invariant")||l.includes("active = if")).map(x=>x.trim()).join("\n");
    ClockwingSyntax.draw(ui("rule"),rule);
    ui("report").textContent=why+(saved?"\n\n"+saved.trimEnd():"");
    ui("saved").textContent="";
    current={key,src,saved,why,raw};
  }
  function run(when){
    gate=when;
    const value=Number(ui("sample").value);
    const calls=rolling.calls.slice(0,5);
    calls[3]="3 3 1 0 10 "+gate+" | rolling[4]("+value+")";
    const inputs=calls.join("\n");
    const trial=ClockwingRun.play(engine,rolling.source,host,inputs);
    const records=trial.summary.split("\n").map(x=>x.split(" · "));
    const late=gate>116;
    if(trial.statuses.join()!==(late?"0,0,0,7,0":"0,0,0,0,0")||
        Number(records[3][2])!==(late?0:282+value)||Number(records[4][2])!==(late?23:288+value))
      throw Error("The guest did not match the independent sum.");
    choose("gate",gate);
    ui("value").textContent=String(value);
    ui("results").replaceChildren(...records.slice(3).map(([index,status,total])=>{
      const row=document.createElement("tr"),th=document.createElement("th");
      th.scope="row";th.textContent=index;row.append(th);
      for(const field of [status.split(" ")[0],total]){
        const td=document.createElement("td");
        td.textContent=field;row.append(td);
      }
      row.classList.toggle("fault",status!=="Ok");
      return row;
    }));
    ui("caption").textContent="Five WebAssembly calls matched the simulator";
    ui("effect").textContent=late?
      "Call 4 was late. It returned the fallback and reset the buffer. Call 5 starts with zeros and returns 23.":
      "The fifth call drops 17 and adds 23. The result is "+records[4][2]+".";
    ui("effect").classList.toggle("fault",late);
    ui("trace").textContent=inputs+"\n\n"+trial.summary;
  }
  function archive(){
    if(!current)return;
    const {key,src,saved,why,raw}=current;
    const commands=["clockwing explore trial/page.cw"];
    if(saved)commands.push("clockwing refute trial/page.cw trial/failure.cwt",
      "python tools/review_case.py trial/page.cw trial/failure.cwt --expect select_page 17");
    else if(key!=="start")commands.push("clockwing verify trial/page.cw","python tools/review_library.py trial/page.cw");
    const readme=["Clockwing 0.8.10 · State invariants",
      "Research preview. Use simulated I/O only. Run code at your own risk.",
      "Extract into a new trial directory inside a trusted native kit.",
      "Run these commands separately from the kit root.",
      variants[key][1],variants[key][2],
      key==="wrong"?"Explore must fail. Both replay checks must succeed.":
      key==="weak"?"All checks should fail. No call sequence can reproduce this transition from the seed.":
      key==="start"?"Expect a rejection before the first call.":"All commands should succeed.",
      "",...commands,"","The browser did not run Lean. No timing guarantee is claimed.",""].join("\n");
    const items=[["README.txt",readme],["page.cw",src],["report.txt",why+"\n"]];
    if(saved)items.push(["failure.cwt",saved]);
    if(raw)items.push(["trace.tsv",raw+"\n"]);
    const link=document.createElement("a");
    link.download="clockwing-invariant-"+key+".zip";
    link.href=URL.createObjectURL(new Blob([ClockwingEvidence.zip(items)],{type:"application/zip"}));
    link.click();
    setTimeout(()=>URL.revokeObjectURL(link.href),10000);
    ui("saved").textContent=saved?"Download includes the two-call test. Check it with the commands in README.txt.":
      "Download includes the source, compiler report and reproduction commands.";
  }
  function fail(e){
    for(const el of document.querySelectorAll("main button,main input"))el.disabled=true;
    ui("failure").textContent="Interactive check unavailable. "+e.message+" Use the native kit or reload.";
  }
  const attempt=fn=>()=>{try{fn()}catch(e){fail(e)}};
  async function main(){
    engine=await loadEngine();
    const params=new URLSearchParams(location.search);
    const key=params.get("version");
    const value=params.get("sample");
    if(value!==null&&/^\d{1,3}$/.test(value)&&Number(value)<=255)ui("sample").value=value;
    ClockwingSyntax.draw(ui("clause"),ui("clause").textContent);
    inspect(Object.hasOwn(variants,key)?key:"working");
    run(params.get("gate")==="117"?117:116);
    for(const b of document.querySelectorAll("[data-variant]"))
      b.addEventListener("click",attempt(()=>inspect(b.dataset.variant)));
    for(const b of document.querySelectorAll("[data-gate]"))
      b.addEventListener("click",attempt(()=>run(Number(b.dataset.gate))));
    ui("sample").addEventListener("input",attempt(()=>run(gate)));
    ui("save").addEventListener("click",attempt(archive));
    for(const el of document.querySelectorAll("main button,main input"))el.disabled=false;
  }
  main().catch(fail);
})();
