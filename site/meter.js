"use strict";
// This panel always compiles the active editor contents. A file selected
// for comparison is read only as bytes, never instantiated or evaluated.
function connectMeter(evaluate,values,save,example,options){
  let active=null, ceiling=0;
  const text=(k,v)=>{byId(k).textContent=v};
  const number=v=>Number(v).toLocaleString("en-US");
  function resetCompare(){
    byId("compareGuest").value="";
    text("compareResult","Select a local Wasm file to compare bytes. The browser never runs the file you select.");
    byId("compareResult").className="note";
  }
  function invalidate(message="The editor changed. Rebuild to use the current program and profile."){
    active=null;
    byId("experiment").hidden=true;
    text("meterStatus",message);
    resetCompare();
  }
  function path(){
    if(!active)return;
    const {binary,metrics:m,scan}=active;
    const selected=byId("scenario").value;
    const mode=selected==="peak"?(m[7]>m[6]?"stale":"pass"):selected;
    const {seed,visit}=pathProbe.run(binary,inspectController,mode);
    if(visit.total>m[3]||visit.begin>m[13]||visit.finish>m[2]||
       (selected==="peak"&&m[8]&&visit.total!==m[3])){
      throw Error("The runtime counter and the proposed bounds disagree.");
    }
    text("pathTotal",number(visit.total)+" opcodes");
    text("pathCause",visit.label);
    byId("pathCause").className=visit.status===0?"pass":"fail";
    byId("beginBar").style.width=(100*visit.begin/scan)+"%";
    byId("finishBar").style.width=(100*visit.finish/scan)+"%";
    byId("jointTick").style.left=(100*m[3]/scan)+"%";
    text("beginCount",visit.begin+" begin");
    text("finishCount",visit.finish+" finish");
    text("independent",m[1]+" + "+m[4]+" = "+scan);
    text("paired",m[3]+" opcodes");
    const detail=visit.total===m[3]?"This run reaches the proposed bound. ":
      "This run takes "+(m[3]-visit.total)+" fewer opcodes than the paired bound. ";
    const reason=visit.label==="Stale"&&m[7]>m[6]?
      "Rejecting an old sample costs more than accepting it here. ":
      ["Sequence","Invalid","Input","Precondition","Postcondition","Arithmetic","Assertion"].includes(visit.label)?
      "An early rejection skips the time checks during finish. ":
      "The black mark shows the paired bound. The full bar adds independent path bounds. ";
    text("pathDetail",detail+reason+"First scan · "+seed.label+" · "+seed.total+" opcodes.");
  }
  function quote(){
    if(!active)return;
    const {source,profile,metrics:m}=active;
    const full=byId("copyMode").value==="all";
    const p=full?128:m[9],g=full?128:m[10];
    const fields=["otherFront","otherBack","opPrice"].map(k=>byId(k).value);
    const offer=[p,g,...fields.slice(0,2)].join(" ");
    const {ok,text:response,metrics:q}=fields.every(s=>/^[0-9]+$/.test(s))?
      evaluate(17,source,profile,[p,g,...fields].join(" ")):
      {ok:false,text:"Enter a whole number in each cost field.",metrics:[]};
    const valid=q.length>=6&&Number.isFinite(q[5]);
    const price=Number(fields[2]);
    active.offer=valid?offer:null;
    byId("getQuote").disabled=!valid;
    const task=example.value+".cw "+example.value+".host";
    text("proofCommand","clockwing refine "+task+" direct.wasm --check Delivery.lean"+
      (valid?"\nclockwing price "+task+" "+offer+" --check Quote.lean":""));
    ceiling=valid?q[5]:0;
    byId("atLimit").disabled=ceiling<1;
    byId("pastLimit").disabled=!valid;
    byId("priceState").className=ok?"pass":"fail";
    if(!valid||!Number.isSafeInteger(price)||price<1){
      text("priceState",response.trim());
      text("frontMargin","");text("backMargin","");text("priceRule","");
      return;
    }
    const a=q[3]-price*q[0],b=q[4]-price*q[1];
    if(ok!==(a>=0&&b>=0))throw Error("Inconsistent admission result");
    text("priceState",ok?"Both budgets fit":a<0&&b<0?"Both budgets exceeded":a<0?"Preparation exceeds its budget":"Publication exceeds its budget");
    const margin=(ns,name)=>name+" · "+number(Math.abs(ns))+" ns "+(ns<0?"over":"left");
    text("frontMargin",margin(a,"Before"));
    text("backMargin",margin(b,"After"));
    text("priceRule",p+" puts and "+g+" gets · at most "+number(q[2])+" opcodes in total. "+
      "Allow "+number(q[0])+" before the time reading and "+number(q[1])+" after it. "+
      "The largest price fitting both tests is "+number(ceiling)+" ns/opcode.");
  }
  function compare(bytes,model){
    let k=0;
    const expected=model.binary;
    while(k<bytes.length&&k<expected.length&&bytes[k]===expected[k])k++;
    const same=k===expected.length&&k===bytes.length;
    byId("compareResult").className="note "+(same?"pass":"fail");
    text("compareResult",same?"All "+number(k)+" bytes match this build. A local comparison does not run Lean.":
      "First difference at byte "+number(k)+" counted from zero. This file does not match the program and profile.");
  }
  function rebuild(){
    invalidate();
    try{
      const [source,profile]=values();
      const raw=evaluate(9,source,profile);
      if(!raw.ok)throw Error(raw.text);
      const bounds=evaluate(16,source,profile);
      if(!bounds.ok)throw Error(bounds.text);
      const binary=Uint8Array.from(raw.text.match(/../g),b=>parseInt(b,16));
      const stats=inspectController(binary);
      const m=bounds.metrics;
      if(stats.functions.begin.path_bound!==m[1]||stats.functions.finish.path_bound!==m[4])
        throw Error("The independent inspector and the compiler disagree.");
      active={binary,source,profile,metrics:m,scan:stats.scan_path_bound};
      text("meterStatus",number(binary.length)+" bytes · "+stats.slots+" slots · "+
        (m[8]?"A two-scan witness is available. ":"No tightness claim for this build. ")+
        "The browser measures a run. Check the bound with Lean.");
      path();quote();
      byId("experiment").hidden=false;
    }catch(error){invalidate("Meter unavailable. "+error.message.trim())}
  }
  function load(preserve){
    byId("costForm").reset();
    byId("scenario").value="peak";
    if(preserve){
      const mode=options.get("scenario");
      if([...byId("scenario").options].some(o=>o.value===mode))byId("scenario").value=mode;
      if(/^[1-9][0-9]{0,9}$/.test(options.get("price")))byId("opPrice").value=options.get("price");
      if(options.get("copy")==="all")byId("copyMode").value="all";
    }
    rebuild();
    if(preserve&&location.hash==="#paths")requestAnimationFrame(()=>byId("paths").scrollIntoView());
  }
  byId("rebuildMeter").disabled=false;
  byId("rebuildMeter").onclick=rebuild;
  byId("scenario").onchange=()=>{try{path()}catch(error){invalidate(error.message)}};
  byId("costForm").oninput=quote;
  byId("costForm").onsubmit=e=>{e.preventDefault();quote()};
  byId("atLimit").onclick=()=>{byId("opPrice").value=ceiling;quote()};
  byId("pastLimit").onclick=()=>{byId("opPrice").value=ceiling+1;quote()};
  byId("getGuest").onclick=()=>{if(active)save("direct.wasm",active.binary)};
  byId("getDelivery").onclick=()=>{
    if(!active)return;
    const proof=evaluate(15,active.source,active.profile);
    if(proof.ok)save("Delivery.lean",proof.text);
    else invalidate(proof.text);
  };
  byId("getQuote").onclick=()=>{
    if(!active?.offer)return;
    const proof=evaluate(18,active.source,active.profile,active.offer);
    if(proof.ok)save("Quote.lean",proof.text);
    else invalidate(proof.text);
  };
  byId("compareGuest").onchange=async e=>{
    const current=active,file=e.target.files[0];
    if(!file||!current)return;
    try{
      if(file.size>65536)throw Error("Choose a direct module no larger than 64 KiB.");
      const bytes=new Uint8Array(await file.arrayBuffer());
      if(active===current&&e.target.files[0]===file)compare(bytes,current);
    }catch(error){if(active===current)text("compareResult",error.message)}
  };
  byId("demoByte").onclick=()=>{
    if(!active)return;
    const copy=active.binary.slice();
    copy[copy.length-1]^=1;
    resetCompare();
    compare(copy,active);
    byId("compareResult").textContent+=" This experiment changed the last data byte of a copy. The instruction counts are unchanged.";
  };
  return {invalidate,rebuild,load};
}
