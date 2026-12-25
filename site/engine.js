"use strict";
const byId=id=>document.getElementById(id);
function chooseClaim(source,never){
  return never?source.replace("assert !open || (ready && !blocked)","assert !open"):source;
}
async function loadEngine(local=window.clockwingOffline){
  const [wasm, examples]=local ? [Uint8Array.from(atob(local.wasm),c=>c.charCodeAt(0)),local.examples] :
    await Promise.all([fetch("compiler.wasm").then(r=>r.arrayBuffer()),fetch("examples.json").then(r=>r.json())]);
  const {instance}=await WebAssembly.instantiate(wasm,{});
  const api=instance.exports, enc=new TextEncoder(),dec=new TextDecoder();
  function evaluate(mode,source,profile="",trace="",observations){
    const inputs=[source,profile,trace];
    if(observations!==undefined)inputs.push(observations);
    return evaluateParts(mode,inputs);
  }
  function evaluateParts(mode,inputs){
    if(inputs.some(s=>s.includes("\0")))return {ok:false,text:"Embedded zero byte",metrics:[]};
    const bytes=enc.encode(inputs.join("\0"));
    const ptr=api.reserve(bytes.length);
    if(!ptr)return {ok:false,text:"Editor limit is 256 KiB",metrics:[]};
    new Uint8Array(api.memory.buffer,ptr,bytes.length).set(bytes);
    const ok=api.evaluate(mode)===0;
    const text=dec.decode(new Uint8Array(api.memory.buffer,api.result_ptr(),api.result_len()));
    return {ok,text,metrics:Array.from({length:16},(_,i)=>api.metric(i))};
  }
  function project(manifest,files,proof=false){
    return evaluateParts(proof?27:26,[manifest,...Object.entries(files).flat()]);
  }
  function events(manifest,files,trace){
    const args=Object.entries(files).flat();
    if(typeof trace==="string")return evaluateParts(35,[manifest,trace,...args]);
    return evaluateParts(trace===true?34:33,[manifest,...args]);
  }
  function mixed(manifest,files,trace){
    const args=Object.entries(files).flat();
    if(typeof trace==="string")return evaluateParts(53,[manifest,trace,...args]);
    return evaluateParts(trace===true?52:51,[manifest,...args]);
  }
  function witness(manifest,files,trace,proof=false){
    return evaluateParts(proof?55:54,[manifest,trace,...Object.entries(files).flat()]);
  }
  function route(manifest,files,operation="report",trace=""){
    const modes={report:56,lineage:57,certificate:58,replay:59};
    if(!Object.hasOwn(modes,operation))return {ok:false,text:"Unknown route operation",metrics:[]};
    return evaluateParts(modes[operation],[manifest,trace,...Object.entries(files).flat()]);
  }
  function units(manifest,files,config){
    const proof=typeof config==="string";
    return evaluateParts(proof?38:37,[manifest,proof?config:"",...Object.entries(files).flat()]);
  }
  function explore(edit,name) {
    return edit.manifest===undefined?evaluate(48,edit.source,name):
      evaluateParts(49,[edit.manifest,name,...Object.entries(edit.files).flat()]);
  }
  function plan(sources,fresh=false){
    return evaluateParts(fresh?62:61,sources);
  }
  return {examples,evaluate,project,events,mixed,witness,route,units,explore,plan};
}
function retime(profile,values){
  for(const key of ["phase","skew","step"]){
    if(!/^[0-9]{1,6}$/.test(values[key]))continue;
    profile=profile.replace(new RegExp("^"+key+" +[0-9]+","m"),key+" "+values[key]);
  }
  return profile;
}

if(typeof module!=="undefined") module.exports={loadEngine};

// Only the documented alternatives can be set from an incoming link.
function thermalVariant(text,{threshold,deadline}){
  if(threshold==="64")text=text.replace("ensures temp < 65","ensures temp < 64");
  if(["57","58"].includes(deadline))text=text.replace("deadline 200","deadline "+deadline);
  return text;
}

function mergeVariant(text,interlock){
  return interlock==="off"?text.replace("east = east && clear","east = east"):text;
}

// Read the full variant from the same file the project compiler exports.
function fanSpecification(original,clauses){
  if(clauses==="1")return original;
  const full=window.ClockwingProjects.complete.files["../paper/examples/complete.cw"];
  if(clauses==="4")return full;
  if(clauses==="3")return full.replace(/^ensures result\(on\) == result\(fan\)\n?$/m,"");
  throw Error("Unknown specification");
}

// Only published variants of the example may be initialized from a link.
// No arbitrary input or source from a URL is loaded into the editor.
function maximumVariant(source,{clauses,limit}) {
  if (clauses==="upper")
    source=source.replace("    ensures { any x in xs { x == result } }\n","");
  if (["93","94"].includes(limit))
    source=source.replace("deadline 120us","deadline "+limit+"us");
  return source;
}
