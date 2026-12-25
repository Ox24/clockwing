"use strict";
(() => {
  // Preserve earlier paper and tutorial links without treating the query
  // string as source code, a redirect destination or an executable script.
  function oldLink() {
    const target = ["#guard","#timing","#wasm","#routes"].includes(location.hash)
      ? "studies.html" : ["#blocks","#system"].includes(location.hash) ? "core.html" : null;
    if (target) location.replace(target + location.search + location.hash);
    return !!target;
  }
  window.addEventListener("hashchange",oldLink);
  if (oldLink()) return;

  const ui=byId;
  const data=window.ClockwingPrograms, programs=data.programs;
  const original=programs.maximum.source;
  const checked=ClockwingRun.checked;
  const link=(key,panel)=>"editor.html?example="+key+"&panel="+panel;
  let engine;

  function report(id,text,problem=false) {
    const out=ui(id);
    out.classList.toggle("issue",problem);
    out.textContent=text;
  }
  function run(event) {
    event?.preventDefault();
    try {
      const values=ui("values").value.split(",").map(x=>x.trim().replace(/^−/,"-"));
      if (values.length!==4 || !values.every(x=>/^-?\d+$/.test(x)))
        throw Error("Enter four integers separated by commas.");
      if (values.some(x=>Number(x) < -32768 || Number(x) > 32767))
        throw Error("Each i16 value must be between −32,768 and 32,767.");
      const call="maximum(["+values.map(Number).join(", ")+"])";
      const returned=checked(engine.evaluate(31,original,call)).trim();
      const test=ClockwingRun.play(engine,original,data.host,call);
      if (test.statuses.length!==1 || test.statuses[0]!==0 ||
          test.summary!=="1 · Ok · "+returned) throw Error("Unexpected result from the entry.");
      report("actual","Result   "+returned);
      ui("observed").textContent="WebAssembly and the reference agree on this call. Simulated I/O.";
    } catch (e) {
      report("actual",e.message,true);
      ui("observed").textContent="Try 8, -3, 5, 2.";
    }
  }
  function showExample() {
    const key=ui("example").value, example=programs[key];
    ui("exampleName").textContent=key+".cw";
    ui("openExample").href=link(key,"calls");
    ui("description").textContent=example.about;
    ClockwingSyntax.draw(ui("listing"),example.source.trimEnd());
    ui("listing").scrollTop=ui("answers").scrollTop=0;
    try {
      const calls=example.calls;
      const outputs=checked(engine.evaluate(31,example.source,calls.join("\n"))).trim().split("\n");
      if (outputs.length!==calls.length || outputs.some((v,i)=>example.results[i]!==v))
        throw Error("The returned values differ from the published examples.");
      ui("answers").textContent=calls.map((line,i)=>line+"\n→ "+outputs[i]).join("\n\n");
      if (!example.library) {
        const outcome=engine.evaluate(0,example.source,data.host);
        checked(outcome);
        ui("cost").textContent=outcome.metrics[0]+" instructions";
      } else {
        checked(engine.evaluate(32,example.source));
        ui("cost").textContent="Library · no deadline";
      }
    } catch (e) {
      ui("answers").textContent=e.message;
      ui("cost").textContent="Check failed";
    }
  }
  function group(key,initial,action) {
    const buttons=[...document.querySelectorAll("[data-"+key+"]")];
    function select(value) {
      for (const b of buttons) b.setAttribute("aria-pressed",String(b.dataset[key]===value));
      action(value);
    }
    for (const button of buttons) {
      button.disabled=false;
      button.onclick=()=>select(button.dataset[key]);
    }
    select(initial);
  }
  function contract(clauses) {
    const source=maximumVariant(original,{clauses});
    const result=checked(engine.evaluate(42,source,programs.maximum.calls[0],"9"));
    const [verdict]=result.split("\n");
    ui("conditions").textContent=source.split("\n").map(s=>s.trim()).filter(s=>s.startsWith("ensures ")).join("\n");
    report("comparison",verdict==="Alternative permitted"?
      "Alternative permitted · 9 satisfies the remaining clause":verdict+" · 9 is absent from the input",
      verdict==="Alternative permitted");
    ui("openContract").href=link("maximum","contract")+(clauses==="upper"?"&clauses=upper":"");
  }
  function repair(which) {
    const demo=data.window;
    const source=which==="original"?demo.source:which==="fixed"?demo.fixed:
      demo.fixed.replace("older = recent;","older = false;");
    const body=source.split("\n").filter(line=>/^    (let hit|older =|recent =)/.test(line));
    ui("case-body").textContent=body.map(line=>line.trim()).join("\n");
    const saved=engine.evaluate(36,source,demo.sequence);
    const contract=engine.evaluate(39,source,"push");
    const values=engine.evaluate(36,source,demo.resultsSuite);
    const original=which==="original", lost=which==="lost";
    if (saved.ok!==!original || contract.ok!==!original || values.ok!==(which==="fixed") ||
        (original && (!saved.text.includes("Postcondition") || !contract.text.includes("slot 10") ||
          !values.text.includes("Postcondition"))) ||
        (lost && !values.text.includes("expected true, got false"))) {
      for (const id of ["case-test","case-clause","case-values"]) ui(id).textContent="Unavailable";
      report("case-result","Unexpected result. Check the program and the tests in a matching kit.",true);
      return;
    }
    ui("case-test").textContent=saved.ok?"Passed":"Failed on call 3";
    ui("case-clause").textContent=contract.ok?"Passed":"Failed";
    ui("case-values").textContent=values.ok?"9 passed":"Failed";
    report("case-result",original?"The third input is false. The function tries to return true.":
      lost?"Three true inputs should give false, false, true. Clearing the older bit gives three false answers.":
      "The repair checks the current bit and saves the two most recent bits for the next call.",!values.ok);
  }
  function timing(limit) {
    const source=maximumVariant(original,{limit});
    const outcome=engine.evaluate(0,source,data.host);
    const [,deadline,,,,,,response]=outcome.metrics;
    if (!Number.isInteger(response)||deadline!==Number(limit)||response<0)
      throw Error("No response bound from the checker.");
    ui("entry").textContent=source.trimEnd().split("\n").pop();
    ui("response").textContent=response+" µs";
    ui("required").textContent=deadline+" µs";
    const diff=deadline-response;
    report("admission",outcome.ok?"Admitted under these assumptions":"Entry refused",!outcome.ok);
    ui("reason").textContent=diff===0?"Equality is allowed. No additional delay is covered.":
      diff>0?"The response bound is "+diff+" µs below the deadline.":
      "The response bound exceeds the deadline by "+(-diff)+" µs. The default freshness limit is also exceeded.";
    ui("openTiming").href=link("maximum","timing")+(limit==="120"?"":"&limit="+limit);
  }

  async function init() {
    if (ui("sample").textContent!==original.trimEnd()) throw Error("Example and compiled program differ.");
    ClockwingSyntax.draw(ui("sample"),original.trimEnd());
    ClockwingSyntax.draw(ui("module-source"),ui("module-source").textContent);
    ClockwingSyntax.draw(ui("restart-source"),ui("restart-source").textContent);
    ClockwingSyntax.draw(ui("shared-source"),ui("shared-source").textContent);
    ClockwingSyntax.draw(ui("elapsed-source"),ui("elapsed-source").textContent);
    ClockwingSyntax.draw(ui("array-source"),ui("array-source").textContent);
    ClockwingSyntax.draw(ui("fold-source"),ui("fold-source").textContent);
    engine=await loadEngine();
    ui("runner").onsubmit=run;
    ui("values").oninput=()=>{
      report("actual","Run to check these values");
      ui("observed").textContent="Four signed 16-bit integers, separated by commas.";
    };
    ui("runner").querySelector("button").disabled=false;
    run();
    ui("example").replaceChildren();
    for (const [key,item] of Object.entries(programs)) ui("example").add(new Option(item.name,key));
    ui("example").value="search";
    ui("example").onchange=showExample;
    ui("example").disabled=false;
    showExample();
    group("clauses","both",contract);
    group("limit","120",timing);
    const failed=engine.explore({source:data.window.source},"push");
    if (failed.ok || failed.text.split("\0")[1]!==data.window.sequence ||
        ui("case-source").textContent!==data.window.sequence.split("\n").slice(1).join("\n").trimEnd())
      throw Error("The generated counterexample differs from the saved test.");
    ClockwingSyntax.draw(ui("case-source"),ui("case-source").textContent);
    group("repair","original",repair);
  }
  init().catch(error=>{
    report("actual","Interactive examples unavailable",true);
    ui("observed").textContent=error.message+" Use the downloadable kit to run the examples.";
  });
})();
