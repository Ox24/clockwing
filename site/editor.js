"use strict";
(() => {
  const ui = byId;
  const data = window.ClockwingPrograms;
  const {checked, linked, play, bundle, direct} = ClockwingRun;
  const code = ui("code");
  const demos = new Map(), drafts = new Map();
  let active, draft, currentPanel = "calls", engine;
  let mark = null, importCount = 0;
  const single = (key, example) => ({
    ...example, path:key+".cw", files:{[key+".cw"]:example.source}, host:data.host,
    calls:example.calls.join("\n"), case:example.calls[0]||"",
    candidate:key==="maximum"?"9":example.results?.[0]||""
  });
  const panels = ["calls","tests","timing","contract"];
  const fields = ["calls","tests","host","case","candidate"];
  const option = (parent, value, text) => parent.add(new Option(text,value));
  function add(name, example) {
    demos.set(name,example);
    option(ui("example"),name,example.name);
  }
  function status(title,text="",kind="ok",detail="") {
    ui("verdict").textContent=title;
    ui("out").textContent=text;
    ui("out").scrollTop=0;
    ui("out").tabIndex=text ? 0 : -1;
    ui("detail").textContent=detail;
    ui("report").dataset.kind=kind;
    ui("locate").hidden=true;
    if (mark) {
      mark=null;
      paint();
    }
  }
  function locate(text) {
    const matched=/^([a-z][a-z0-9_]*\.cw):(\d+) ·/.exec(text);
    const line=/\bline (\d+)\b/.exec(text);
    if (matched && Object.hasOwn(draft.files,matched[1])) {
      mark={path:matched[1],row:Number(matched[2])};
    } else if (line && !draft.manifests && !/simulation line|test line|profile line/.test(text)) {
      mark={path:draft.path,row:Number(line[1])};
    }
    if (!mark || mark.row<1 || mark.row>draft.files[mark.path].split("\n").length) {
      mark=null; return;
    }
    ui("locate").hidden=false;
    ui("locate").textContent="Show "+(draft.manifests?mark.path+" · ":"")+"line "+mark.row;
    paint();
  }
  function rejected(e) {
    const text=String(e.message || e);
    const partial=/^INCONCLUSIVE/.test(text);
    status(partial?"Limit reached":"Check failed",text,partial?"waiting":"bad",
      partial?"No conclusion. Use the CLI to verify the program symbolically.":"");
    if (draft && !partial) locate(text);
  }
  function snapshot() {
    return {
      source:draft.files[draft.path],
      manifest:draft.manifests?.[draft.binding],files:draft.files,
      manifests:draft.manifests,binding:draft.binding,
      calls:draft.calls,tests:draft.tests,host:draft.host
    };
  }
  function save(name, value, type="text/plain;charset=utf-8") {
    const url=URL.createObjectURL(new Blob([value],{type}));
    const link=document.createElement("a");
    link.href=url;
    link.download=name;
    document.body.append(link);
    link.click();
    link.remove();
    setTimeout(()=>URL.revokeObjectURL(url),20000);
  }
  function cursor() {
    const t=code.value.slice(0,code.selectionDirection==="backward"?code.selectionStart:code.selectionEnd);
    ui("cursor").textContent="Ln "+t.split("\n").length+", Col "+(t.length-t.lastIndexOf("\n"));
  }
  function sync() {
    ui("numbers").scrollTop=code.scrollTop;
    ui("ink").scrollTop=code.scrollTop;
    ui("ink").scrollLeft=code.scrollLeft;
  }
  function paint() {
    const text=code.value;
    if (text.length<=65536 && text.split("\n").length<=4096)
      ClockwingSyntax.draw(ui("ink"),text+"\n",mark?.path===draft.path?mark.row:0);
    else ui("ink").textContent=text+"\n";
    ui("numbers").textContent=Array.from({length:Math.min(65536,text.split("\n").length)},(_,i)=>i+1).join("\n")+"\n";
    sync(); cursor();
  }
  function listing() {
    const name=draft.manifests?"units/program.cwp":"program.cw";
    ui("instructions").textContent=[
      ...(draft.tests.trim()?["clockwing test "+name+" cases.cwt"]:[]),
      "clockwing verify "+name,
      "",
      "# For an entry with a host and deadline",
      "clockwing attest "+name+" profile.host program.wasm --check Origin.lean"
    ].join("\n");
    ui("dirty").hidden=!draft.edited;
  }
  function file(path) {
    draft.path=path;
    ui("file").value=path;
    ui("fileName").textContent=path;
    code.value=path.endsWith(".cwp")?draft.manifests[draft.binding]:draft.files[path];
    code.setSelectionRange(0,0);
    code.scrollTop=0; code.scrollLeft=0;
    paint();
  }
  function files() {
    ui("binding").hidden=!draft.manifests || Object.keys(draft.manifests).length===1;
    ui("file").hidden=!draft.manifests;
    ui("fileName").hidden=!!draft.manifests;
    ui("binding").replaceChildren();
    ui("file").replaceChildren();
    if (draft.manifests) {
      for (const name of Object.keys(draft.manifests)) option(ui("binding"),name,name);
      ui("binding").value=draft.binding;
      option(ui("file"),draft.binding+".cwp",draft.binding+".cwp");
      for (const name of Object.keys(draft.files)) option(ui("file"),name,name);
    }
    file(draft.path);
  }
  function written() {
    draft.edited=true;
    listing();
    ui("function").hidden=true;
    ui("function").value="";
    status("Edited","Run a check on the current text.","waiting");
  }
  function panel(name) {
    currentPanel=panels.includes(name)?name:"calls";
    for (const button of document.querySelectorAll("[data-panel]")) {
      const shown=button.dataset.panel===currentPanel;
      button.setAttribute("aria-pressed",String(shown));
      ui(button.dataset.panel+"Pane").hidden=!shown;
    }
  }
  function promptText() {
    ui("faults").hidden=!draft.script;
    ui("faults").textContent=draft.script===draft.calls?"Use plain calls":"Try a late call";
    ui("callHint").textContent=draft.calls.split("\n").some(s=>s.split("//")[0].includes("|"))
      ?"Use Run WebAssembly for stamps. The last three fields are age, start and completion check in µs."
      :draft.library || draft.binding==="library"
      ?"This library has no entry. Call any function by name. Add an entry to run WebAssembly."
      :"Each run starts with fresh state. WebAssembly runs the timed entry only.";
  }
  function switchTo(key,first=false) {
    active=key;
    if (!drafts.has(key)) drafts.set(key,structuredClone(demos.get(key)));
    draft=drafts.get(key);
    ui("example").value=key;
    ui("context").textContent=draft.about;
    for (const id of fields) ui(id).value=draft[id]||"";
    ui("function").hidden=true; ui("function").value="";
    mark=null;
    files(); listing(); promptText(); format();
    panel(first?new URLSearchParams(location.search).get("panel"):"calls");
    status("Ready","Run a function or check the source.","waiting");
    if (!draft.edited && !draft.imported && currentPanel==="calls" && draft.calls) action("run");
    if (!draft.edited && currentPanel==="contract" && draft.case) action("compare");
    if (currentPanel==="timing") action("time");
  }
  function format() {
    const packed=draft.format==="packed";
    ui("format").value=packed?"packed":"typed";
    ui("includeState").checked=Boolean(draft.includeState);
    ui("uniquenessHint").textContent=(packed
      ?"Uniqueness compares all stored fields, even unused payloads."
      :"Uniqueness compares values. An absent option has no visible payload.")
      +" Up to 500,000 evaluations per entry. Use the CLI for larger domains.";
    ui("caseLabel").textContent=packed?"Inputs, then old state":"Function call";
    ui("candidateLabel").textContent=packed?"Result, then next state":"Proposed return value";
    ui("compareHint").textContent=packed?"List scalars in declaration order. Use commas and 0 or 1 for booleans."
      :"Check one call from initial state, keeping its state updates fixed. Enter a literal, such as 9 or some(0).";
  }
  function compare(source) {
    if (draft.format!=="packed") {
      const result=checked(engine.evaluate(42,source,draft.case||"",draft.candidate||""));
      const [verdict,program,proposal,scope]=result.split("\n");
      status(verdict,program+"\n"+proposal,verdict==="Alternative permitted"?"bad":"ok",scope);
      locate(verdict);
      return;
    }
    const table=checked(engine.evaluate(40,source,draft.case||"",draft.candidate||"")).trimEnd();
    const [head,row]=table.split("\n").map(line=>line.split("\t"));
    const verdict=row[0];
    const fields=row.slice(1).map((item,i)=>head[i+1]+" = "+item).join("\n");
    if (verdict==="program")
      status("Matches the implementation",fields,"ok","This input gives the proposed answer. Other answers may also satisfy the contract.");
    else if (verdict==="permitted")
      status("Alternative permitted",fields,"bad","A different stored assignment also satisfies the requirements. Inactive payloads may give the same typed result.");
    else {
      status("Candidate excluded",fields+"\n"+verdict,"ok","One of the stated requirements rules out this particular proposal.");
      locate(verdict);
    }
  }
  function timing(source) {
    const r=engine.evaluate(0,source,draft.host);
    if (!r.ok) {
      status("Deadline check refused",r.text,"bad","Fix the reported condition before compiling this entry.");
      return;
    }
    const a=r.metrics;
    status(a[7]+" µs ≤ "+a[2]+" µs",r.text,"ok",
      "Conditional bound for this entry. Shared CPU time and hardware assumptions require separate evidence.");
  }
  function action(kind) {
    try {
      const edit=snapshot();
      if (kind==="sourceZip" || kind==="proof") {
        const timed=kind==="proof";
        const zip=bundle(engine,edit,timed,ClockwingEvidence);
        save(timed?"clockwing-verification.zip":"clockwing-project.zip",zip,"application/zip");
        status(timed?"Proof inputs exported":"Project saved",
          timed?"The browser generated a proposal. Run the commands in README.txt with Lean to check it.":"The ZIP preserves your sources, host settings and any calls and tests.",
          "waiting","No proof has been checked in the browser.");
        return;
      }
      const source=linked(engine,edit);
      const get=(mode,...args)=>checked(engine.evaluate(mode,source,...args));
      switch (kind) {
        case "run": {
          const calls=draft.calls.split("\n").map(s=>s.split("//")[0].trim()).filter(Boolean);
          if (calls.some(x=>x.includes("|"))) throw Error("Run WebAssembly accepts timing stamps. For ordinary calls, remove the prefix ending in |.");
          const output=get(31,calls.join("\n"));
          status(calls.length===1?"Return value":"Return values",output,"ok","Functional evaluation · no timing assumption");
          break;
        }
        case "guest": {
          const r=play(engine,source,draft.host,draft.calls);
          const n=r.statuses.filter(x=>x!==0).length;
          status(n?"WebAssembly · "+n+" fault"+(n===1?"":"s"):"WebAssembly · all calls returned",r.summary,n?"bad":"ok",
            "The guest matched the reference on every fault code and output byte. The "+r.bytes.length+"-byte module ran with simulated times.");
          break;
        }
        case "test": status("Unit tests passed", get(36,draft.tests)); break;
        case "check": status("Source checked",get(32)); break;
        case "explore": {
          const result=engine.evaluate(39,source,ui("function").value);
          if (!result.ok && result.text.startsWith("Choose a function from ")) {
            ui("function").replaceChildren(new Option("Function",""));
            for (const name of result.text.slice("Choose a function from ".length).split(", ")) option(ui("function"),name,name);
            ui("function").hidden=false;
            status("Select a function",result.text+". Then choose Explore inputs.","waiting");
          } else status("Exhaustive search passed",checked(result));
          break;
        }
        case "ir": status("Intermediate representation",get(4)); break;
        case "time": timing(source); break;
        case "compare": compare(source); break;
        case "finite": {
          const packed=draft.format==="packed";
          const answer=get((packed?43:28)+(draft.includeState?1:0));
          const unique=answer.startsWith("The contract determines");
          const title=draft.includeState?"Transition determined":"Output determined";
          status(unique?title:"Alternative found",answer,unique?"ok":"bad",
            packed?"Compared packed fields, including inactive payloads.":"Compared values using Clockwing equality.");
          break;
        }
        case "wasm": {
          const module=direct(engine,source,draft.host);
          save("program.wasm",module.bytes,"application/wasm");
          status("WebAssembly exported",module.bytes.length+" bytes · compiled from the current source","waiting",
            "Use Export proof inputs to check the guest and its assumptions with Lean.");
          break;
        }
      }
    } catch (e) {rejected(e);}
  }
  async function open(files) {
    if (!files.length) return;
    if (files.length>20) throw Error("Select at most 16 source files, a manifest, a test suite, a call script and a profile.");
    const values=Object.create(null), sources=Object.create(null);
    const decoder=new TextDecoder("utf-8",{fatal:true});
    for (const f of files) {
      const match=/^([A-Za-z0-9_-]+)\.(cw|cwp|cwt|host|cwr)$/.exec(f.name);
      if (!match) throw Error("Unsupported filename. Use letters, digits, underscore or hyphen with a Clockwing extension.");
      const ext=match[2];
      if (f.size>({cw:65536,cwp:16384,cwt:65536,host:16384,cwr:262144})[ext])
        throw Error(f.name+" is too large for this editor.");
      const text=decoder.decode(await f.arrayBuffer()).replace(/\r\n?/g,"\n");
      if (text.includes("\0")) throw Error("Embedded zero byte in "+f.name);
      if (ext==="cw") {
        if (Object.hasOwn(sources,f.name)) throw Error("Duplicate source file");
        sources[f.name]=text;
      } else {
        if (values[ext]) throw Error("Select only one ."+ext+" file at a time.");
        values[ext]={name:match[1],text};
      }
    }
    const names=Object.keys(sources);
    if (!names.length || names.length>16 || (names.length!==1 && !values.cwp))
      throw Error("Open one .cw program or a .cwp manifest with all of its .cw files.");
    const manifest=values.cwp;
    const item={
      files:sources,path:names[0],name:(manifest?manifest.name+".cwp":names[0])+" · local",
      host:values.host?.text??data.host,calls:values.cwr?.text??"",tests:values.cwt?.text??"",
      about:"Local copy with LF line endings. Save your changes before leaving this page.",
      imported:true
    };
    if (manifest) {
      item.manifests={[manifest.name]:manifest.text};
      item.binding=manifest.name;
    }
    const name="import"+(++importCount);
    add(name,item);
    switchTo(name);
    action("check");
  }
  function attach() {
    ui("example").onchange=event=>switchTo(event.target.value);
    ui("includeState").onchange=()=>{
      draft.includeState=ui("includeState").checked;
      status("Scope changed","Check uniqueness again with the new scope.","waiting");
    };
    ui("format").onchange=()=>{
      const next=ui("format").value;
      const examples=active==="maximum"?["8,-3,5,2","9"]:["",""];
      const args=[draft.case||"",draft.candidate||""];
      [draft.case,draft.candidate]=draft.last || examples;
      draft.last=args;
      draft.format=next;
      ui("case").value=draft.case;
      ui("candidate").value=draft.candidate;
      format();
      status("Ready","Check the proposed result.","waiting");
    };
    ui("file").onchange=e=>file(e.target.value);
    ui("binding").onchange=e=>{
      draft.binding=e.target.value;
      if (draft.path.endsWith(".cwp")) draft.path=draft.binding+".cwp";
      files(); promptText();
      status("Entry changed","Check this configuration before making a claim.","waiting");
    };
    ui("save").onclick=()=>save(draft.path,code.value);
    ui("reset").onclick=()=>{
      if (draft.edited && !window.confirm("Discard this example’s edits, including calls, tests and host settings?")) return;
      drafts.delete(active); switchTo(active);
    };
    ui("open").onclick=()=>ui("import").click();
    ui("import").onchange=async e=>{
      const list=Array.from(e.target.files);
      e.target.value="";
      try {await open(list);} catch (err) {rejected(err);}
    };
    ui("faults").onclick=()=>{
      if (draft.calls===draft.script) {
        draft.calls=draft.plain;
      } else {
        draft.plain=draft.calls;
        draft.calls=draft.script;
      }
      ui("calls").value=draft.calls;
      promptText();written();
      action("guest");
    };
    for (const button of document.querySelectorAll("[data-panel]")) {
      button.onclick=()=>panel(button.dataset.panel);
    }
    for (const key of ["run","guest","check","test","explore","ir","time","compare","finite","wasm","sourceZip","proof"]) {
      ui(key).onclick=()=>action(key);
    }
    for (const id of fields) {
      ui(id).oninput=()=>{
        draft[id]=ui(id).value;
        written();
        if (id==="calls") promptText();
      };
    }
    ui("locate").onclick=()=>{
      if (!mark) return;
      file(mark.path);
      const lines=code.value.split("\n");
      const start=mark.row===1?0:lines.slice(0,mark.row-1).join("\n").length+1;
      code.focus();
      code.setSelectionRange(start,start+lines[mark.row-1].length);
      code.scrollTop=Math.max(0,parseFloat(getComputedStyle(code).lineHeight)*(mark.row-3));
      sync();
    };
    code.oninput=()=>{
      if (draft.path.endsWith(".cwp")) draft.manifests[draft.binding]=code.value;
      else draft.files[draft.path]=code.value;
      written();paint();
    };
    code.onscroll=sync;
    code.onkeyup=code.onclick=code.onselect=cursor;
    ui("work").onkeydown=e=>{
      if ((e.ctrlKey||e.metaKey) && e.key==="Enter") {
        e.preventDefault();
        action({calls:draft.script===draft.calls?"guest":"run",tests:"test",timing:"time",contract:"compare"}[currentPanel]);
      }
    };
    window.addEventListener("resize",sync);
  }
  async function init() {
    engine=await loadEngine();
    ui("example").replaceChildren();
    for (const [key,program] of Object.entries(data.programs)) add(key,single(key,program));
    const box=data.mailbox;
    add("mailbox",{...box,path:"mailbox.cw",binding:"periodic",host:data.host,calls:box.calls.join("\n"),
      case:box.calls[0],candidate:box.results[0].replace("data: none","data: none(u8)")});
    add("draft",single("main",{name:"New program",source:"",tests:"",calls:[],
      about:"Write a function, add calls and run them. Add an entry when you need a deadline."}));
    attach();
    const params=new URLSearchParams(location.search);
    if(params.get("example")==="maximum") {
      const sample=demos.get("maximum");
      const source=maximumVariant(sample.source,{
        clauses:params.get("panel")==="contract" ? params.get("clauses") : null,
        limit:params.get("panel")==="timing" ? params.get("limit") : null
      });
      if(source!==sample.source) {
        sample.files[sample.path]=source;
        sample.about=params.get("panel")==="contract"
          ? "Variation with one postcondition. The program returns 8, but the remaining clause also permits 9."
          : "Variation with a tighter deadline. Check the bound from the example host profile.";
      }
    }
    switchTo(demos.has(params.get("example"))?params.get("example"):"maximum",true);
    ui("open").disabled=ui("example").disabled=false;
    ui("work").inert=false;
  }
  init().catch(e=>{
    ui("work").inert=false;
    status("Editor unavailable",String(e.message||e),"bad","Open the complete offline kit or reload the page.");
  });
})();
