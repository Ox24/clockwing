"use strict";
(() => {
  const ui = byId;
  const data = window.ClockwingPrograms;
  const {checked, linked, play, bundle, direct} = ClockwingRun;
  const code = ui("code");
  const demos = new Map(), drafts = new Map();
  let active, draft, currentPanel = "calls", engine;
  let members=[], regression=null;
  let mark = null, importCount = 0, steps = [];
  const single = (key, example) => ({
    ...example, path:key+".cw", files:{[key+".cw"]:example.source}, host:data.host,
    calls:example.calls.join("\n"), case:example.calls[0]||"",
    candidate:example.candidate??example.results?.[0]??""
  });
  const panels = ["calls","tests","timing","contract"];
  const fields = ["calls","tests","host","case","candidate"];
  const option = (parent, value, text) => parent.add(new Option(text,value));
  function add(name, example) {
    demos.set(name,example);
    option(ui("example"),name,example.name);
  }
  function status(title,text="",kind="ok",detail="") {
    steps=[];
    regression=null;
    ui("regression").hidden=true;
    ui("trace").setAttribute("aria-expanded","false");
    ui("stepper").hidden=true;
    ui("slotPanel").hidden=true;
    ui("ir").setAttribute("aria-expanded","false");
    ui("outline").hidden=true;
    ui("check").setAttribute("aria-expanded","false");
    members=[];
    ui("ink").classList.remove("tracing");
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
    // Program lines, script rows and calls use different coordinates.
    // The Rust reader counts byte columns. Source up to the first
    // invalid character is ASCII. Only comments can contain Unicode.
    const head=text.split("\n",1)[0];
    const matched=/^([a-z][a-z0-9_]*\.cw):(\d+) ·/.exec(head);
    const line=/\bline (\d+)(?: column (\d+))?/.exec(head);
    const row=Number(line?.[1]), col=Number(line?.[2])||0;
    const call=/^call (\d+)\b/.exec(head);
    let label="";
    if (matched && Object.hasOwn(draft.files,matched[1])) {
      mark={path:matched[1],row:Number(matched[2]),col:Number(/\bcolumn (\d+)/.exec(head)?.[1])||0};
    } else if (call) {
      // Ignore the comment and blank lines stripped by Run calls.
      const source=draft.calls.split("\n");
      const rows=source.map((s,i)=>s.split("//")[0].trim()?i+1:0).filter(Boolean);
      const n=rows[Number(call[1])-1];
      if (!n) return;
      const indentation=source[n-1].length-source[n-1].trimStart().length;
      mark={field:"calls",row:n,col:col?col+indentation:0};
    } else if (/^proposed (call|return value) — /.test(head)) {
      mark={field:head.startsWith("proposed call")?"case":"candidate",row:1,col};
    } else if (line && /^test (?:[A-Za-z][A-Za-z0-9_]* · )?line /.test(head)) {
      mark={field:"tests",row,col};
    } else if (line && head.startsWith("simulation line ")) {
      mark={field:"calls",row,col};
    } else if (line && head.startsWith("profile line ")) {
      mark={field:"host",row,col};
    } else if (line && head.startsWith("project line ") && draft.manifests) {
      mark={path:draft.binding+".cwp",row,col};
    } else if (line && !draft.manifests) {
      mark={path:draft.path,row,col};
    } else if (line && draft.manifests && !head.startsWith("project ")) {
      // A linked result, e.g. the clause excluding a candidate.
      try { mark={...traceLocation(row),col}; } catch { return; }
    }
    if (!mark) return;
    let buffer;
    if (mark.field) {
      label=({tests:"tests",calls:"calls",host:"host",case:"call",candidate:"candidate"})[mark.field];
      buffer=ui(mark.field).value;
    } else {
      label=draft.manifests?mark.path:"";
      buffer=mark.path.endsWith(".cwp")?draft.manifests[draft.binding]:draft.files[mark.path];
    }
    if (mark.row<1 || !buffer || mark.row>buffer.split("\n").length) {mark=null; return;}
    ui("locate").hidden=false;
    ui("locate").textContent="Show "+(label?label+" · ":"")+"line "+mark.row;
    paint();
  }
  function showLocation() {
    if (!mark) return;
    const {path,field,row,col}=mark;
    if (field) {
      panel(({tests:"tests",calls:"calls",host:"timing",case:"contract",candidate:"contract"})[field]);
    } else if (draft.path!==path) file(path);
    const area=field?ui(field):code;
    const lines=area.value.split("\n");
    const start=row===1?0:lines.slice(0,row-1).join("\n").length+1;
    const line=lines[row-1];
    let left=start,right=start+line.length;
    if (col) {
      const index=Math.min(col-1,line.length);
      const token=/^(?:[A-Za-z0-9_]+|\.\.=|==|!=|<=|>=|&&|\|\||->|=>|\.\.|[-+*/%]=|.)/u.exec(line.slice(index));
      left+=index;
      right=left+(token?.[0].length??0);
    }
    area.focus();
    area.setSelectionRange(left,right);
    area.scrollTop=Math.max(0,parseFloat(getComputedStyle(area).lineHeight)*(row-3));
    if (area===code) {
      const font=getComputedStyle(area);
      const ctx=document.createElement("canvas").getContext("2d");
      if (ctx) {
        ctx.font=font.fontSize+" "+font.fontFamily;
        const tab=Number.parseInt(font.tabSize,10)||4;
        const chars=line.slice(0,left-start).replace(/\t/g," ".repeat(tab));
        const x=ctx.measureText(chars).width;
        const end=x+ctx.measureText(line.slice(left-start,right-start)).width;
        area.scrollLeft=end>area.clientWidth-24 ? Math.max(0,x-area.clientWidth/3) : 0;
      }
      sync();cursor();
    }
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
  // One reversible layout change. Keep the saved selection and scroll
  // position local to this file, and drop it as soon as the text changes.
  let previousLayout = null;
  function clearLayout() {
    previousLayout=null;
    ui("pretty").textContent="Format";
    ui("prettyTests").textContent="Format tests";
  }
  function positionAfterLayout(before,after,offset) {
    // Whitespace is the only thing the formatter may edit.
    const count=before.slice(0,offset).replace(/\s/g,"").length;
    if (!count) return 0;
    let seen=0;
    for (let i=0;i<after.length;i++) if (!/\s/.test(after[i]) && ++seen===count) return i+1;
    return after.length;
  }
  function layout(id) {
    const field=ui(id);
    const button=ui(id==="code"?"pretty":"prettyTests");
    if (button.hidden) return;
    try {
      const undo=previousLayout?.id===id?previousLayout:null;
      const before=field.value;
      const after=undo?undo.text:checked(engine.evaluate(46,before));
      if (before===after) {
        status("Already formatted","The current layout is unchanged.");
        return;
      }
      const saved={id,text:before,edited:draft.edited,top:field.scrollTop,left:field.scrollLeft,
        start:field.selectionStart,end:field.selectionEnd,direction:field.selectionDirection};
      const restore=undo||{
        start:positionAfterLayout(before,after,saved.start),
        end:positionAfterLayout(before,after,saved.end),
        direction:saved.direction,top:saved.top,left:0
      };
      field.value=after;
      field.focus({preventScroll:true});
      field.setSelectionRange(restore.start,restore.end,restore.direction);
      field.scrollTop=restore.top;
      field.scrollLeft=restore.left;
      field.dispatchEvent(new Event("input",{bubbles:true}));
      if (undo) {
        draft.edited=undo.edited;
        listing();
        status("Layout restored","The previous text is back.");
      } else {
        previousLayout=saved;
        button.textContent="Undo format";
        status("Formatted","Tokens and comments are unchanged. "+(id==="code"
          ?"Check the source again before exporting a proof.":"Run the tests to check the edited file."));
      }
    } catch (e) { rejected(e); }
  }
  function editingKey(e) {
    if (e.isComposing || !["code","tests"].includes(e.target.id)) return;
    const field=e.target;
    if (e.altKey && e.shiftKey && e.key.toLowerCase()==="f") {
      e.preventDefault(); layout(field.id); return;
    }
    if ((e.ctrlKey||e.metaKey) && !e.shiftKey && e.key.toLowerCase()==="z" && previousLayout?.id===field.id) {
      e.preventDefault(); layout(field.id); return;
    }
    if (e.key!=="Enter" || e.ctrlKey || e.metaKey || e.shiftKey || e.altKey ||
        field.selectionStart!==field.selectionEnd || (field===code && draft.path.endsWith(".cwp"))) return;
    const pos=field.selectionStart;
    const line=field.value.slice(field.value.lastIndexOf("\n",pos-1)+1,pos);
    const pad=line.match(/^[ \t]*/)[0];
    const opens=!line.includes("//") && /[{[(]\s*$/.test(line);
    if (!opens && !pad) return;
    const between=opens && /^[}\])]/.test(field.value.slice(pos));
    const first="\n"+pad+(opens?"    ":"");
    e.preventDefault();
    field.setRangeText(first+(between?"\n"+pad:""),pos,pos,"end");
    field.setSelectionRange(pos+first.length,pos+first.length);
    field.dispatchEvent(new Event("input",{bubbles:true}));
  }
  function file(path) {
    clearLayout();
    ui("pretty").hidden=path.endsWith(".cwp");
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
    clearLayout();
    draft.edited=true;
    listing();
    ui("function").value="";
    status("Edited","Run a check on the current text.","waiting");
  }
  function panel(name) {
    if (steps.length) status("Ready","Run a check on the current text.","waiting");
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
      ?"This library has no entry. Call a public function by name. Add an entry to run WebAssembly."
      :"Each run starts with fresh state. WebAssembly runs the timed entry only.";
  }
  function switchTo(key,first=false) {
    active=key;
    if (!drafts.has(key)) drafts.set(key,structuredClone(demos.get(key)));
    draft=drafts.get(key);
    ui("example").value=key;
    ui("context").textContent=draft.about;
    for (const id of fields) ui(id).value=draft[id]||"";
    ui("function").value="";
    mark=null;
    files(); listing(); promptText(); format();
    panel(first?new URLSearchParams(location.search).get("panel"):"calls");
    status("Ready","Run a function or check the source.","waiting");
    if (active==="window" && !draft.edited && currentPanel==="calls") {
      action("explore");return;
    }
    if (first && new URLSearchParams(location.search).get("panel")==="ir") {
      action("ir"); return;
    }
    if (first && new URLSearchParams(location.search).get("panel")==="functions") {
      action("check"); return;
    }
    if (!draft.edited && !draft.imported && currentPanel==="calls" && draft.calls)
      action(first && new URLSearchParams(location.search).get("panel")==="trace"?"trace":"run");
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
  function chosen() { return members[ui("function").selectedIndex]; }
  function showMember() {
    const m=chosen();
    if (!m) return;
    draft.selection=m.name;
    const loc=traceLocation(m.line);
    ui("goDefinition").textContent=loc.path+" · line "+loc.row+" ↗";
    ui("signature").textContent=m.signature;
    const count=(n,label)=>n+" "+label+(+n===1?"":"s");
    ui("memberInfo").textContent=[
      m.binding?"Entry · "+m.binding:"Callable function · no separate deadline",
      count(m.ops,"operation")+" · "+count(m.cells,"persistent cell")+" · "+m.input+" B in · "+m.output+" B out",
      count(m.pre,"precondition")+" · "+count(m.post,"postcondition")
    ].join("\n");
  }
  function outline(text) {
    const rows=text.split("\n").map(line=>{
      const [row,name,signature,ops,cells,input,output,pre,post,binding,call]=line.split("\t");
      if (!call || !Number.isInteger(+row)) throw Error("Incomplete function listing");
      return {line:+row,name,signature,ops,cells,input,output,pre,post,binding,call};
    });
    status(rows.length===1?"One signature checked":rows.length+" signatures checked","","ok",
      "Only callable functions appear here. All definitions passed type and resource checks. Run clockwing verify FILE to check their contracts. Timing applies only to the entry.");
    members=rows;
    const field=ui("function");
    field.replaceChildren();
    for (const m of members) option(field,m.name,m.name+(m.binding?" · entry":""));
    const preferred=members.find(m=>m.name===draft.selection) || members.find(m=>m.binding) || members[0];
    field.value=preferred.name;
    ui("outline").hidden=false;
    ui("check").setAttribute("aria-expanded","true");
    showMember();
  }
  function appendCall() {
    const m=chosen();
    if (!m) return;
    panel("calls");
    const calls=ui("calls"), n=calls.value.length;
    const gap=n && !calls.value.endsWith("\n")?"\n":"";
    calls.setRangeText(gap+m.call,n,n,"end");
    calls.dispatchEvent(new Event("input",{bubbles:true}));
    calls.focus();
    calls.setSelectionRange(n+gap.length+m.name.length+1,calls.value.length-1);
    calls.scrollTop=calls.scrollHeight;
    const stamped=calls.value.split("\n").some(s=>s.split("//")[0].includes("|"));
    status("Call appended",m.call,"waiting",stamped?
      "This list contains timing stamps. To call a helper, first remove the stamps and use Run calls.":
      "Edit the arguments, then use Run calls. The template checks types only and may fail a precondition.");
  }
  // Names and source positions are navigation aids. The generated proof
  // checks the complete assignment of requests to retained slots.
  function instructions(listing,table) {
    const [header,...lines]=table.trimEnd().split("\n");
    if (header!=="request\tslot\tfirst\tsource\tcall\tfunction\tinstruction" || !lines.length)
      throw Error("No register assignment for this entry.");
    const slots=new Map();
    const rows=lines.map((l,i)=>{
      const [id,slot,first,line,call,name,op]=l.split("\t");
      if (!slots.has(slot)) slots.set(slot,i);
      if (i!==+id || slots.get(slot)!==+first || !op || !name || !(+line>0) || !(+call>0))
        throw Error("Invalid register assignment at request "+i);
      return {id:i,slot:+slot,first:+first,line:+line,call:+call,name,op};
    });
    const retained=slots.size;
    status(rows.length+" requests → "+retained+" instructions","","ok",
      "Requests and registers start at 0. Verify the register assignment locally with clockwing verify FILE. The editor has only compiled the entry.");
    const choices=ui("slotFilter"), position=ui("slotPosition");
    choices.replaceChildren();
    const groups=new Map();
    const group=(key,label,test)=>{
      const items=rows.filter(test);
      if (!items.length) return;
      option(choices,key,label+" · "+items.length);
      groups.set(key,items);
    };
    group("reuse","Reused values",r=>r.first!==r.id);
    group("all","All requests",()=>true);
    group("checks","Explicit checks",r=>/^(Require|Assert|Ensure)\(/.test(r.op));
    group("writes","Writes",r=>/^(Write|Next)\(/.test(r.op));
    function link(id,label,line) {
      const loc=traceLocation(line);
      const button=ui(id);
      button.textContent=label+" "+(draft.manifests?loc.path+" · ":"")+"line "+loc.row+" ↗";
      button.onclick=()=>{mark=loc; showLocation(); paint();};
    }
    function render(index) {
      const chosen=groups.get(choices.value);
      const j=Math.max(0,Math.min(index,chosen.length-1)), r=chosen[j], prior=rows[r.first];
      const duplicate=r.first!==r.id;
      ui("slotCount").textContent=(j+1)+" of "+chosen.length;
      position.max=chosen.length; position.value=j+1; position.disabled=chosen.length===1;
      ui("prevSlot").disabled=j===0; ui("nextSlot").disabled=j===chosen.length-1;
      ui("logical").textContent="Request "+r.id;
      ui("retained").textContent="Register "+r.slot;
      ui("slotOp").textContent=r.name+"\n"+r.op;
      link("slotSource","Source",r.line);
      ui("slotCall").hidden=r.call===r.line;
      if(r.call!==r.line)link("slotCall","Call",r.call);
      ui("slotFirst").hidden=!duplicate;
      if(duplicate)link("slotFirst","First use",prior.call===r.call?prior.line:prior.call);
      ui("slotNote").textContent=duplicate
        ?"Request "+r.id+" uses the value that request "+r.first+" stored in register "+r.slot+"."
        :/^(Assert|Require|Ensure|Write|Next)\(/.test(r.op)
        ?"This check or write keeps its own instruction at every occurrence."
        :"This request produces a new register. Its cost counts towards the deadline.";
    }
    choices.onchange=()=>render(0);
    position.oninput=()=>render(+position.value-1);
    ui("prevSlot").onclick=()=>render(+position.value-2);
    ui("nextSlot").onclick=()=>render(+position.value);
    ui("saveSlots").onclick=()=>save("clockwing-registers.tsv",table.trimEnd()+"\n","text/tab-separated-values;charset=utf-8");
    ui("fullListing").open=false;
    ui("irText").textContent=listing;
    ui("slotPanel").hidden=false;
    ui("ir").setAttribute("aria-expanded","true");
    render(0);
  }
  function timing(source) {
    const r=engine.evaluate(0,source,draft.host);
    if (!r.ok) {
      status("Deadline check refused",r.text,"bad","Fix the reported condition before compiling this entry.");
      locate(r.text);
      return;
    }
    const a=r.metrics;
    status(a[7]+" µs ≤ "+a[2]+" µs",r.text,"ok",
      "This bound covers the timed entry and its calls. Other sizes and shared CPU interference need their own checks.");
  }
  function traceLocation(row) {
    if (!draft.manifests) return {path:draft.path,row};
    // The linker appends one line feed after each source unit, even if
    // the unit already ends with a line feed. Follow its manifest order.
    for (const raw of draft.manifests[draft.binding].split("\n")) {
      const line=raw.split("#")[0].trim();
      if (!line) continue;
      const path=line.split(/\s+/)[1];
      const count=draft.files[path].split("\n").length;
      if (row<=count) return {path,row};
      row-=count;
    }
    throw Error("Source line outside linked project");
  }
  function showTrace(cursor) {
    if (!steps.length) return;
    const i=Math.max(0,Math.min(cursor,steps.length-1));
    const s=steps[i];
    const slider=ui("position");
    slider.value=String(i+1);
    const label="Step "+(i+1)+" of "+steps.length;
    ui("stepCount").textContent=label;
    slider.setAttribute("aria-valuetext",label+" · "+s.kind+" "+s.value);
    ui("previous").disabled=i===0;
    ui("next").disabled=i+1===steps.length;
    const loc=traceLocation(s.row);
    mark=loc;
    if (draft.path!==loc.path) file(loc.path);
    else paint();
    code.scrollTop=Math.max(0,parseFloat(getComputedStyle(code).lineHeight)*(loc.row-4));
    sync();
    const actual=draft.files[loc.path].split("\n")[loc.row-1];
    ui("stepLine").textContent=actual.trim();
    ui("stepWhere").textContent="Call "+s.call+" · "+loc.path+" · line "+loc.row;
    ui("out").textContent=s.kind+(s.value?"   "+s.value:"");
    ui("report").dataset.kind=s.failed?"bad":"ok";
    const failures={limit:"Loop limit exceeded",reset:"State reset",invariant:"State invariant failed on entry",preserve:"State invariant failed before commit",requires:"Precondition failed",ensures:"Postcondition failed",assert:"Assertion failed"};
    ui("verdict").textContent=s.failed?failures[s.kind]:s.kind==="restart"?"Instance restarted":s.kind==="fold"?"Fold accumulator":"Source trace";
  }
  function trace(text) {
    let count=0;
    const events=text.split("\n").map(line=>{
      const [row,level,kind,value]=line.split("\t");
      if (kind==="call" && level==="0") count++;
      if (!count || !Number.isInteger(+row) || +row<1 || value===undefined)
        throw Error("Invalid source trace");
      const failed=kind==="limit" || kind==="reset" ||
        (["requires","ensures","assert","invariant","preserve"].includes(kind) && value==="false");
      return {row:+row,kind,value,call:count,failed};
    });
    status("Source trace","","ok","Source and compiled code agree on values, state and faults for these calls. Steps show the source path, with no timing claim.");
    steps=events;
    ui("stepper").hidden=false;
    ui("position").max=String(steps.length);
    ui("trace").setAttribute("aria-expanded","true");
    ui("ink").classList.add("tracing");
    const firstFault=steps.findIndex(s=>s.failed);
    showTrace(firstFault<0 ? 0 : firstFault);
  }
  function exploration(result,source) {
    if (result.ok) {
      status("Exhaustive search passed",result.text);
      return;
    }
    const [why,suite]=result.text.split("\0");
    rejected(Error(why));
    if (!suite) return;
    regression={source,suite};
    ui("verdict").textContent="Counterexample reproduced";
    ui("regression").hidden=false;
    ui("detail").textContent="This test fails from initial state. After a repair, every call must succeed. Add expected values to check the answers.";
  }
  function keepRegression(download) {
    if (!regression) return;
    try {
      const {source,suite}=regression;
      // Guard programmatic changes as well as normal editor input events.
      if (linked(engine,snapshot())!==source) throw Error("The program changed. Explore inputs again.");
      if (download) {
        save("regression.cwt",suite);
        return;
      }
      const tests=ui("tests"), before=tests.value;
      const joined=checked(engine.evaluate(50,source,before,suite));
      if (!joined.startsWith(before) || !joined.endsWith(suite)) throw Error("Cannot preserve the test buffer.");
      panel("tests");
      tests.value=joined;
      tests.dispatchEvent(new Event("input",{bubbles:true}));
      tests.focus({preventScroll:true});
      tests.setSelectionRange(joined.length-suite.length,joined.length);
      tests.scrollTop=tests.scrollHeight;
      status("Regression added","Run tests before and after the repair. Save the project to keep the edited test file.","waiting");
    } catch (e) {
      // Keep the separate download available if an existing test name
      // conflicts, a test is unfinished or the combined file is too big.
      ui("detail").textContent="Tests unchanged. "+String(e.message||e);
    }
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
        case "trace":
        case "run": {
          const calls=draft.calls.split("\n").map(s=>s.split("//")[0].trim()).filter(Boolean);
          if (calls.some(x=>x.includes("|"))) throw Error("Run WebAssembly accepts timing stamps. For ordinary calls, remove the prefix ending in |.");
          if (kind==="trace") { trace(get(45,calls.join("\n"))); break; }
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
        case "check": outline(get(47)); break;
        case "explore": {
          const result=engine.explore(edit,chosen()?.name||"");
          if (!result.ok && result.text.startsWith("Choose a function from ")) {
            outline(get(47));
            ui("detail").textContent="Choose a function, then select Explore this function.";
          } else exploration(result,source);
          break;
        }
        case "ir": instructions(get(4),get(60)); break;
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
      const examples=draft.packedExample??["",""];
      const args=[draft.case||"",draft.candidate||""];
      [draft.case,draft.candidate]=draft.last || examples;
      draft.last=args;
      draft.format=next;
      ui("case").value=draft.case;
      ui("candidate").value=draft.candidate;
      format();
      status("Ready","Check the proposed result.","waiting");
    };
    ui("file").onchange=e=>{
      if (steps.length) status("Ready","Run the trace again to follow the selected call.","waiting");
      file(e.target.value);
    };
    ui("position").oninput=e=>showTrace(Number(e.target.value)-1);
    ui("previous").onclick=()=>showTrace(Number(ui("position").value)-2);
    ui("next").onclick=()=>showTrace(Number(ui("position").value));
    ui("binding").onchange=e=>{
      draft.binding=e.target.value;
      if (draft.path.endsWith(".cwp")) draft.path=draft.binding+".cwp";
      files(); promptText();
      status("Entry changed","Check this configuration before making a claim.","waiting");
    };
    ui("pretty").onclick=()=>layout("code");
    ui("prettyTests").onclick=()=>layout("tests");
    ui("appendRegression").onclick=()=>keepRegression(false);
    ui("downloadRegression").onclick=()=>keepRegression(true);
    ui("work").addEventListener("keydown",editingKey);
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
    for (const key of ["run","trace","guest","check","test","explore","ir","time","compare","finite","wasm","sourceZip","proof"]) {
      ui(key).onclick=()=>action(key);
    }
    for (const id of fields) {
      ui(id).oninput=()=>{
        draft[id]=ui(id).value;
        written();
        if (id==="calls") promptText();
      };
    }
    ui("function").onchange=showMember;
    ui("goDefinition").onclick=()=>{
      const m=chosen();
      if (!m) return;
      mark=traceLocation(m.line);
      showLocation();
      paint();
    };
    ui("tryMember").onclick=()=>action("explore");
    ui("addCall").onclick=appendCall;
    ui("locate").onclick=showLocation;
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
    add("start",{...data.starter,path:"main.cw",binding:"app",case:"distance(-5, 3)",candidate:"9"});
    add("features",{...data.features,path:"main.cw",binding:"app",host:data.host,
      case:"summarize[3]([3, -2, 4])",candidate:"Features { peak: 4, travel: 11 }"});
    add("window",single("broken",data.window));
    add("delay",single("delay",data.delay));
    add("restart",single("restart",data.restart));
    add("rolling",single("rolling",data.rolling));
    for (const [key,item] of Object.entries(data.folds)) add(key,single(key,item));
    for (const [key,item] of Object.entries(data.instances)) add(key,single(key,item));
    for(const [key,name,about,calls,answer] of [
      ["pixel","RGB565 pixel","Pack three little-endian 16-bit components into a single display word.",
       ["pixel([255, 255, 0, 0, 0, 0])","pixel([0, 8, 0, 4, 0, 8])"],"63488"],
      ["elapsed","Counter difference","Read two counter values and compute their difference modulo 65,536.",
       ["elapsed([254, 255, 2, 0])","elapsed([1, 0, 0, 0])"],"4"]
    ]){
      add(key,{name,about,calls:calls.join("\n"),case:calls[0],candidate:answer,
        files:{"wire.cw":data.wire["wire.cw"],[key+".cw"]:data.wire[key+".cw"]},
        path:key+".cw",binding:key,manifests:{[key]:data.wire[key+".cwp"]},
        tests:data.wire[key+".cwt"],script:data.wire[key+".cwr"].trim(),host:data.host});
    }
    add("pulse",single("pulse",data.pulse));
    add("windows",single("windows",data.windows));
    add("page",single("page",{
      name:"Buffer selection",source:data.page,tests:"test switches { expect select_page(true) == 1; expect select_page(true) == 0; }\n",
      calls:["select_page(true)","select_page(true)","select_page(false)"],results:["1","0","0"],
      about:"Keep page 2 reserved. Change the second assignment arm to 2, then export a failing test from the contract panel."
    }));
    add("difference",{...single("difference",{
      name:"Sample difference",source:data.trend["difference.cw"],tests:data.trend["difference.cwt"],
      calls:["difference(15)","difference(255)","difference(128)"],results:["15","240","-127"],
      about:"Save a sample and return the change. The history clause bounds how many earlier calls can affect that result."
    }),host:data.trend["difference.host"]});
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
    const requested=demos.get(params.get("example"));
    const path=params.get("file");
    if(path&&requested?.manifests&&Object.hasOwn(requested.files,path))requested.path=path;
    switchTo(demos.has(params.get("example"))?params.get("example"):"maximum",true);
    ui("open").disabled=ui("example").disabled=false;
    ui("work").inert=false;
  }
  init().catch(e=>{
    ui("work").inert=false;
    status("Editor unavailable",String(e.message||e),"bad","Open the complete offline kit or reload the page.");
  });
})();
