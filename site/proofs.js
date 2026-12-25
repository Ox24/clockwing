"use strict";
(()=>{
  const ui=byId;
  const {wire:files,host}=window.ClockwingPrograms;
  const {checked}=ClockwingRun;
  const variants={
    source:["Unchanged decoder","Both projects start with the same module. It defines a private helper and a public function for three frame sizes."],
    comment:["A comment changes the file","The inserted comment changes the file bytes. The two token sequences still agree through the end of the module."],
    contract:["An additional postcondition","The low byte of a decoded word must equal the first input byte. This condition is true, but its runtime checks change the cost of the caller."],
    invalid:["A false postcondition","The word 0xFFFF is legal. The new clause rejects it. A fast response cannot establish functional correctness."],
    deadline:["A tighter counter deadline","Only the entry declaration changes. The compiler can assign the same library proofs even when the new deadline is impossible under the supplied costs."]
  };
  let engine,current,variant;
  function preset(key,files) {
    const contract="ensures { result == hi * 256 + lo }";
    const original=files["wire.cw"];
    const second=key==="comment"?"// Each word starts with the low byte.\n"+original:
      key==="contract"?original.replace(contract,contract+"\n        ensures { result % 256 == lo }"):
      key==="invalid"?original.replace(contract,contract+"\n        ensures { result < 65535 }"):
      original;
    const entry=key==="deadline"?files["elapsed.cw"].replace("120us","105us"):files["elapsed.cw"];
    return [second,entry];
  }
  function choose(key,value){
    for(const b of document.querySelectorAll("[data-"+key+"]"))
      b.setAttribute("aria-pressed",String(b.dataset[key]===value));
  }
  function showFile(key){
    const labels={wire:"wire.cw · shared library",pixel:"pixel.cw · display",elapsed:"elapsed.cw · counter"};
    ClockwingSyntax.draw(ui("listing"),files[key+".cw"].trimEnd());
    ui("filename").textContent=labels[key];
    ui("open").href="editor.html?example="+(key==="elapsed"?"elapsed":"pixel")+(key==="wire"?"&file=wire.cw":"");
    choose("file",key);
  }
  function link(name,lib,source){
    return checked(engine.units(files[name+".cwp"],{"wire.cw":lib,[name+".cw"]:source}));
  }
  function empty(summary,reason,error=""){
    current=null;
    ui("failure").textContent=error;
    ui("data").hidden=true;
    ui("summary").textContent=summary;
    ui("reason").textContent=reason;
    ui("saved").textContent="";
    ui("save").disabled=true;
    ui("raw").textContent="";
    ui("members").replaceChildren();
  }
  function changed(){
    variant="custom";
    choose("change","");
    ui("edit-name").textContent="Your counter project";
    ui("change").textContent="The display project still uses the original decoder. Compile your changes to compare definitions.";
    empty("Edits pending","Update the plan to see new results.");
  }
  function table(rows){
    for(const row of rows){
      const tr=document.createElement("tr"),th=document.createElement("th");
      th.scope="row";th.textContent=row[2];
      const ops=document.createElement("td"),kind=document.createElement("td");
      ops.textContent=row[3];
      kind.textContent={fresh:"Fresh",entry:"Fresh entry",reuse:"Reuse"}[row[5]];
      if(row[5]==="reuse")kind.className="reuse";
      tr.append(th,ops,kind);
      ui("members").append(tr);
    }
  }
  function render(){
    empty("Compiling…","");
    const lib=ui("library").value, entry=ui("entry").value, fresh=ui("fresh").checked;
    const first=link("pixel",files["wire.cw"],files["pixel.cw"]);
    const second=link("elapsed",lib,entry);
    const proposal=engine.plan([first,second],fresh);
    const plan=checked(proposal).trimEnd()+"\n";
    const [total,reused]=proposal.metrics;
    const rows=plan.trimEnd().split("\n").slice(2).map(s=>s.split("\t")).filter(r=>r[0]==="2");
    const donor=rows.find(r=>r[5]==="reuse");
    const tests=engine.evaluate(36,second,files["elapsed.cwt"]);
    const timing=engine.evaluate(0,second,host);
    const costs=/= (\d+) us \/ (\d+) us deadline/.exec(timing.text);
    const count=/(\d+) checks?/.exec(tests.text);
    ui("summary").textContent=(total-reused)+" fresh · "+reused+" reused";
    ui("reason").textContent=fresh?"Reuse is disabled. The same source and entry checks still apply.":
      donor?"The projects share a prefix of "+donor[7]+" tokens through "+donor[8]+" definitions. Entry points always require fresh proofs.":
      "No complete matching declaration supplies a reusable definition. All proofs must be established afresh.";
    table(rows);
    ui("tests").textContent=tests.ok?(count?count[1]+" checks passed":"Passed"):"Failed";
    ui("tests").classList.toggle("failed",!tests.ok);
    ui("timing").textContent=costs?costs[1]+" µs / "+costs[2]+" µs":"Unavailable";
    ui("timing").classList.toggle("failed",!timing.ok);
    let note="The example profile admits this entry. Verify both programs and their compiled guests separately.";
    if(!tests.ok)note="The counter tests failed. "+tests.text.split("\n")[0];
    if(!timing.ok)note=(!tests.ok?note+" ":"")+(costs&&Number(costs[1])>Number(costs[2])?
      "The modeled response exceeds the deadline by "+(Number(costs[1])-Number(costs[2]))+" µs.":
      "The compiler did not admit this deployment. See the complete output.");
    ui("conclusion").classList.toggle("failed",!tests.ok||!timing.ok);
    ui("conclusion").textContent=note;
    ui("raw").textContent=plan+"\n"+tests.text+"\n\n"+timing.text;
    current={variant,lib,entry,plan,fresh};
    ui("data").hidden=false;
    ui("save").disabled=false;
  }
  function compile(){
    try{render()}catch(e){empty("No assignment","Check the edited files, then update the plan.",e.message)}
  }
  function select(key){
    variant=key;
    [ui("library").value,ui("entry").value]=preset(key,files);
    [ui("edit-name").textContent,ui("change").textContent]=variants[key];
    ui("client").open=key==="deadline";
    choose("change",key);
    compile();
  }
  function save(){
    if(!current)return;
    const {variant:key,lib,entry,plan,fresh}=current;
    const a="trial/display/pixel.cwp",b="trial/counter/elapsed.cwp";
    const group="clockwing verify "+a+" --with "+b+(fresh?" --fresh":"");
    const outline=[
      "Clockwing 0.8.10 · Verification across two projects",
      "Research preview. Simulated I/O only. Inspect the sources and run at your own risk.",
      "Extract into a new trial directory inside a trusted Clockwing 0.8.10 native kit.",
      "Run each command from the kit root with Lean 4.19.0 and Z3 4.15.3 available.",
      "The browser generated a plan. It did not run Lean. The prices are hypothetical.",
      "",
      key==="custom"?"User edits. Check all results independently.":variants[key].join(". "),
      key==="invalid"?"Expect counter tests, grouped verification and independent review to fail.":
      key==="deadline"||key==="contract"?"Functional checks should pass. Counter timing must fail.":
      key==="custom"?"Edited sources may fail any check.":"All checks should pass.",
      "",
      group+" --plan",group,
      "python tools/review_group.py trial/plan.tsv "+a+" "+b,
      "",
      "Verify each deployment separately. Stop on any failed check for that project."
    ];
    const items=[["plan.tsv",plan],["local.host",host]];
    for(const [name,folder,path] of [["pixel","display",a],["elapsed","counter",b]]){
      const library=name==="pixel"?files["wire.cw"]:lib;
      const code=name==="pixel"?files["pixel.cw"]:entry;
      items.push([folder+"/wire.cw",library],[folder+"/"+name+".cw",code]);
      for(const ext of [".cwp",".cwt",".cwr"]){
        const file=name+ext;
        items.push([folder+"/"+file,files[file]]);
      }
      const check="trial/"+folder+"/checked";
      outline.push("","clockwing test "+path+" "+path.slice(0,-1)+"t",
        "clockwing check "+path+" trial/local.host",
        "clockwing verify "+path+" trial/local.host --emit "+check,
        "python tools/review.py "+path+" trial/local.host "+check+"/program.wasm",
        "clockwing simulate "+path+" trial/local.host "+path.slice(0,-1)+"r");
    }
    items.push(["README.txt",outline.join("\n")+"\n"]);
    const link=document.createElement("a");
    link.download="clockwing-proofs-"+key+(fresh?"-fresh":"")+".zip";
    link.href=URL.createObjectURL(new Blob([ClockwingEvidence.zip(items)],{type:"application/zip"}));
    link.click();
    setTimeout(()=>URL.revokeObjectURL(link.href),10000);
    ui("saved").textContent="The archive includes both source projects, their tests, the model and the plan. Follow README.txt to check them locally.";
  }
  async function main(){
    engine=await loadEngine();
    const params=new URLSearchParams(location.search),key=params.get("change");
    const editable=["library","entry"];
    for(const el of document.querySelectorAll("main button,main input,main textarea"))el.disabled=false;
    for(const b of document.querySelectorAll("[data-change]"))b.onclick=()=>select(b.dataset.change);
    for(const b of document.querySelectorAll("[data-file]"))b.onclick=()=>showFile(b.dataset.file);
    for(const id of editable){
      ui(id).oninput=changed;
      ui(id).onkeydown=e=>{
        if(e.key==="Enter"&&(e.ctrlKey||e.metaKey)){e.preventDefault();compile()}
      };
    }
    ui("compile").onclick=compile;
    ui("save").onclick=save;
    ui("fresh").onchange=compile;
    ui("fresh").checked=params.get("fresh")==="1";
    showFile("wire");
    select(Object.hasOwn(variants,key)?key:"source");
  }
  main().catch(e=>{
    empty("Compiler unavailable","Use the native kit or reload.",e.message);
    for(const el of document.querySelectorAll("main button,main input,main textarea"))el.disabled=true;
  });
})();
