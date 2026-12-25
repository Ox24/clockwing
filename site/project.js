"use strict";
// This editor only packages files from an explicit in-memory project.
// Analysis, ordering, bytecode, bounds and proof text all come from Rust.
const ClockwingProject=(()=>{
  function decimal(s){
    if(!/^[0-9]+$/.test(s)||!Number.isSafeInteger(+s))throw Error("Invalid job duration");
    return Number(s);
  }
  function entry(name){
    // Project paths are fixed labels. Refuse ambiguous, absolute and
    // escaping archive entries including user-modified file dictionaries.
    const dest=name.startsWith("../")?name.slice(3):"systems/"+name;
    if(!/^(?:examples|blocks|paper\/examples|profiles|systems)\/[a-z][a-z0-9_-]*\.(cw|host)$/.test(dest))
      throw Error("Unsupported archive path");
    return dest;
  }
  function analyze(engine,{manifest,files}){
    const proposal=engine.project(manifest,files);
    if(!proposal.ok)return {ok:false,report:proposal.text,jobs:[],explored:false};
    const [report,...rows]=proposal.text.split("\0");
    if(rows.length<1||rows.length>8)throw Error("Invalid task count");
    const results=new Map();
    const jobs=rows.map(row=>{
      const fields=row.split("\t");
      if(fields.length!==9)throw Error("Invalid job record");
      const [name,source,profile,,,,,,hex]=fields;
      if(!Object.hasOwn(files,source)||!Object.hasOwn(files,profile))throw Error("Missing file");
      const [phase,period,wake,response,deadline]=fields.slice(3,8).map(decimal);
      if(!/^(?:[0-9a-f]{2})+$/.test(hex))throw Error("Malformed bytecode");
      const bytes=Uint8Array.from(hex.match(/../g),i=>parseInt(i,16));
      if(!WebAssembly.validate(bytes))throw Error("Invalid guest module");
      if(!results.has(source))results.set(source,engine.evaluate(1,files[source]));
      const {ok,text}=results.get(source);
      const review=ok?"exhaustive":/INCONCLUSIVE/i.test(text)?"inconclusive":"failed";
      return {name,source,profile,phase,period,wake,response,deadline,bytes,review,text};
    });
    return {ok:jobs.every(j=>j.review!=="failed"),report,jobs,
      explored:jobs.every(j=>j.review==="exhaustive")};
  }
  function archive(engine,project,writer){
    // Regenerate every file from one snapshot. Do not mix the last result
    // with an edit, even if a caller bypasses the disabled download button.
    const result=analyze(engine,project);
    if(!result.ok)throw Error("Fix the rejected project before export.");
    const proof=engine.project(project.manifest,project.files,true);
    if(!proof.ok)throw Error(proof.text);
    const all=[["systems/deployment.cws",project.manifest]];
    const paths=new Set();
    for(const [name,contents] of Object.entries(project.files)){
      const path=entry(name);
      if(paths.has(path))throw Error("Duplicate project path");
      paths.add(path);
      all.push([path,contents]);
    }
    const header=[
      "Clockwing 0.8.10    Deployment review",
      "",
      "Research preview. Use simulated I/O only. Keep off live machinery.",
      "Review code before executing it. You run it at your own risk.",
      "To the extent permitted by law, the authors and contributors provide",
      "Clockwing without warranty and accept no liability for loss or damage",
      "arising from its use. Mandatory rights and liabilities remain unaffected.",
      "https://ox24.github.io/clockwing/#caution",
      "",
      "This ZIP contains a proposed schedule and generated proof, not a proof result.",
      "The browser estimates time from your stated bounds. Lean must still check",
      "the program, the direct WebAssembly files and the deployment obligations.",
      "",
      "Review the manifest and the input files before use. From the extracted",
      "directory with Clockwing 0.8.10, Lean 4.19.0 and Z3 4.15.3 on PATH",
      "",
      "clockwing system systems/deployment.cws --check generated",
      "",
      "Or verify the data using the fixed checker in a trusted source kit",
      "",
      "python /path/to/clockwing/tools/review_system.py systems/deployment.cws generated",
      "",
      "The latter needs Python, Lake and Lean. The default initial witness is",
      "offset 0 with each input as close to zero as its type permits. Override",
      "one with --example INDEX=OFFSET,VALUE,... if necessary.",
      "",
      "Results depend on your declared processor, host, timing and I/O assumptions.",
      "The sample numbers are illustrative. Completion means output handoff.",
      "",
      "Browser exploration (50,000 transitions per program)",
      ...result.jobs.flatMap((j,i)=>["",i+"   "+j.source,j.text]),""
    ].join("\n");
    all.push(["README.txt",header],["generated/schedule.txt",result.report],
      ["generated/System.lean",proof.text]);
    result.jobs.forEach((j,i)=>all.push(["generated/task-"+i+".wasm",j.bytes]));
    return writer.zip(all);
  }
  return {analyze,archive};
})();
if(typeof module!=="undefined")module.exports=ClockwingProject;
