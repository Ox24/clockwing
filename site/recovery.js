"use strict";
(() => {
  const ui=byId;
  const {instances,programs,host}=window.ClockwingPrograms;
  const files={varint:programs.varint,decode:instances.decode,parallel:instances.parallel,receive:instances.receive};
  const {play,checked}=ClockwingRun;
  const runs=new Map();
  let engine,marked=true,failed=false;
  const hex=n=>n.toString(16).padStart(2,"0").toUpperCase();
  const failIf=(bad,why)=>{if(bad)throw Error(why)};
  function choose(key,value){
    for(const button of document.querySelectorAll("[data-"+key+"]"))
      button.setAttribute("aria-pressed",String(button.dataset[key]===value));
    ui("saved").textContent="The ZIP includes the four programs you ran, your inputs, local host profile, expected results and replay commands.";
  }
  function record(key,lines,late=-1){
    const calls=lines.join("\n");
    const run=play(engine,files[key].source,host,calls);
    const rows=run.summary.split("\n").map(x=>x.split(" · "));
    failIf(rows.length!==lines.length||run.statuses.some((s,i)=>s!==(i===late?7:0)),
      "Unexpected call status in "+key+".");
    runs.set(key,{calls,...run});
    return rows.map(r=>r[2]);
  }
  function table(id,rows,style){
    ui(id).replaceChildren(...rows.map((values,i)=>{
      const row=document.createElement("tr"),th=document.createElement("th");
      th.scope="row";th.textContent=String(i+1);row.append(th);
      for(const field of values){
        const td=document.createElement("td");
        td.textContent=String(field);row.append(td);
      }
      style(row,i);
      return row;
    }));
  }
  function log(...keys){
    return keys.map(k=>runs.get(k).calls+"\n\n"+runs.get(k).summary).join("\n\n");
  }
  function decode(first){
    marked=first;
    choose("mark",first?"yes":"no");
    const box=ui("word");
    const value=box.valueAsNumber;
    const valid=box.validity.valid&&Number.isInteger(value)&&value>=0&&value<=65535;
    box.setAttribute("aria-invalid",String(!valid));
    ui("download").disabled=!valid||failed;
    ui("hint").textContent=valid?"":"Enter an integer from 0 to 65,535 to run the decoder.";
    if(!valid){
      ui("decoded").replaceChildren();
      for(const id of ["encoded","interpretation","byteLog"])ui(id).textContent="";
      ui("decodedWord").textContent="Waiting for input";
      return;
    }
    const [encoding]=record("varint",["encode("+value+")"]);
    const match=/^Encoded \{ bytes: \[(\d+), (\d+), (\d+)\], used: ([123]) \}$/.exec(encoding);
    failIf(!match,"Unrecognized encoder reply.");
    const fresh=match.slice(1,1+Number(match[4])).map(Number);
    const bytes=[255,255,...fresh],starts=bytes.map((_,i)=>i===0||(i===2&&first));
    const tokens=record("decode",bytes.map((b,i)=>"decode("+b+", "+starts[i]+")"))
      .map(token=>token.replace(/^Token\./,""));
    const expected=first?fresh.map((_,i)=>i+1===fresh.length?"Done("+value+")":"More"):
      [fresh[0]===0?"Overlong":fresh[0]>3?"Overflow":"Done("+(16383+16384*fresh[0])+")",
        ...fresh.slice(1).map(()=>"Idle")];
    failIf(tokens.join()!==["More","More",...expected].join(),"Unexpected decoder result.");
    table("decoded",bytes.map((b,i)=>[hex(b),starts[i],tokens[i]]),(row,i)=>{
      if(i===2)row.className="cut";
      if(i===2&&first)row.cells[2].className="active";
    });
    ui("encoded").textContent="The shortest encoding of "+value+" is "+fresh.map(hex).join(" ")+".";
    ui("decodedWord").textContent=first?tokens.at(-1):tokens[2];
    ui("decodeResult").classList.toggle("issue",!first);
    const terms=fresh.map((b,i)=>(i?String(128**i)+" × ":"")+(b%128));
    ui("interpretation").textContent=first?
      "The marker discards the old partial value. "+(fresh.length>1?terms.join(" + ")+" = "+value+".":"This byte is a complete integer."):
      (tokens[2]==="Overlong"?"A zero third digit is redundant. The decoder rejects it.":
      tokens[2]==="Overflow"?"Only two bits remain in the old integer. This byte does not fit.":
      "This byte finishes the previous integer. The result is valid but it belongs to the wrong message.")+
      (fresh.length>1?" Further unmarked bytes return Idle.":"");
    ui("byteLog").textContent=log("varint","decode");
  }
  function scope(key){
    const parent=key==="parent"||key==="both",child=key==="child"||key==="both";
    choose("branch",key);
    const lines=["parallel(15, 100, false, false)","parallel(28, 101, "+parent+", "+child+")",
      "parallel(30, 102, false, false)"];
    const results=record("parallel",lines).map(row=>JSON.parse(row));
    const left=[parent?3:15,parent||child?7:15];
    failIf(JSON.stringify(results)!==JSON.stringify([[3,7,3,7],[...left,100,100],[28,28,101,101]]),
      "Unexpected branch history.");
    const trace=checked(engine.evaluate(45,files.parallel.source,lines.slice(0,2).join("\n")));
    const rows=trace.split("\n").map(r=>r.split("\t"));
    const relevant=rows.slice(1+rows.findIndex(r=>r[2]==="commit"));
    const cells=relevant.filter(r=>r[2]==="restart").map(r=>r[3]);
    const expected=parent?["l.saved = 3","l.child.prev = 7"]:child?["l.child.prev = 7"]:[];
    failIf(cells.join()!==expected.join(),"Unexpected set of restarted cells.");
    table("stateRows",results,(row,i)=>{
      if(i===1)for(const j of [1,2])if(left[j-1]!==15)row.cells[j].className="active";
    });
    ui("scopeNote").textContent=({
      neither:"Both left cells return the value saved on the first call.",
      child:"The left child reads its seed, 7. Its parent still reads 15.",
      parent:"Restarting the left parent restores both 3 and 7 before the call.",
      both:"The two conditions overlap. Each left cell restarts once."
    })[key]+" The right branch reads 100 in both cells.";
    ui("states").textContent=lines[1]+"\n\n"+relevant.map(r=>r[0].padStart(2)+"  "+"  ".repeat(Number(r[1]))+
      r[2].padEnd(10)+r[3]).join("\n");
  }
  function receiver(key){
    choose("event",key);
    const late=key==="late",edge=key==="edge",gap=key==="gap",half=key==="half";
    const ids=[17,half?145:gap?19:18,gap?20:19,0,1];
    const samples=[10,250,251,25,21];
    const calls=ids.map((n,i)=>(i===1&&(late||edge)?"1 1 1 0 10 "+(late?341:340)+" | ":"")+
      "receive(true, "+(i===0||i===3)+", "+n+", "+samples[i]+")");
    const out=record("receive",calls,late?1:-1);
    const replies=out.map(x=>{
      const match=/^Reading \{ status: Status\.(\w+), change: (?:none|some\((-?\d+)\)) \}$/.exec(x);
      failIf(!match,"Unrecognized receiver reply.");
      return [match[1],match[2]===undefined?"—":Number(match[2])>0?"+"+match[2]:match[2].replace("-","−")];
    });
    const kind=gap?"Gap":half?"Ambiguous":late?"Fault":"Next";
    failIf(replies.map(r=>r[0]).join()!==["Start",kind,half?"Hold":late?"First":"Next","Start","Next"].join()||
      replies.map(r=>r[1]).join()!==["—",edge?"+240":"—",half||late?"—":"+1","—","−4"].join(),
      "Unexpected receiver output.");
    table("messagesTable",replies.map((r,i)=>[ids[i],...r]),(row,i)=>{
      if(i===1)row.className="cut"+(late?" fault":"");
    });
    ui("messageNote").textContent=({
      gap:"Serial 18 is missing. The receiver accepts 19 as a new baseline. It can publish a difference at 20.",
      half:"The jump from 17 to 145 is ambiguous. Even 19 must wait. A trusted start at call 4 allows a difference at call 5.",
      edge:"The sample arrives in sequence. The 340 µs gate plus 10 µs for commit meets the 350 µs deadline exactly.",
      late:"The 341 µs gate plus 10 µs for commit is too late. The entry returns its fallback and resets. The next sample establishes a new baseline."
    })[key];
    ui("rxLog").textContent=log("receive");
  }
  function save(){
    const items=[["local.host",host]],commands=[];
    for(const [key,file] of Object.entries(files)){
      const {calls,summary,frames}=runs.get(key);
      items.push([key+".cw",file.source],[key+".cwr",calls+"\n"],[key+".txt",summary+"\n"],
        [key+".tsv",frames+"\n"]);
      commands.push("clockwing simulate "+key+".cw local.host "+key+".cwr",
        "clockwing simulate "+key+".cw local.host "+key+".cwr --frames");
    }
    const text=["Clockwing 0.8.10 · Restarting a stateful call","",
      "Research preview. Run at your own risk. No warranty. Use an isolated test environment.",
      "Only use a trusted installation of the compiler. Costs and input events are hypothetical.",
      "The first two programs encode your value and consume the resulting byte stream.",
      "Compare each command's output with the matching .txt or .tsv file.",
      "A simulated late call intentionally exercises the fallback if you selected that case.","",
      ...commands,"","For source verification with Lean and Z3, run",
      "clockwing verify varint.cw --with decode.cw","clockwing verify parallel.cw","clockwing verify receive.cw",
      "","The browser compared the generated WebAssembly with the simulator. It did not run Lean.",
      "The application proofs are in projects/decoder and projects/recovery in the native kit.",""].join("\n");
    const link=document.createElement("a");
    link.download="clockwing-restart.zip";
    link.href=URL.createObjectURL(new Blob([ClockwingEvidence.zip([["README.txt",text],...items])],{type:"application/zip"}));
    link.click();
    setTimeout(()=>URL.revokeObjectURL(link.href),10000);
    ui("saved").textContent="The archive includes README.txt with commands for this run.";
  }
  function fail(e){
    failed=true;
    for(const el of document.querySelectorAll("main button,main input"))el.disabled=true;
    ui("failure").textContent="Interactive check unavailable. "+e.message+" Use the native kit or reload.";
  }
  const attempt=fn=>()=>{try{fn()}catch(e){fail(e)}};
  async function main(){
    engine=await loadEngine();
    const params=new URLSearchParams(location.search);
    const value=params.get("word");
    if(value!==null&&/^\d{1,5}$/.test(value)&&Number(value)<=65535)ui("word").value=value;
    for(const id of ["listing","branches","dx"])ClockwingSyntax.draw(ui(id),ui(id).textContent);
    for(const [key,run,initial] of [["mark",v=>decode(v==="yes"),"yes"],["branch",scope,"child"],["event",receiver,"gap"]]){
      let active=initial;
      for(const button of document.querySelectorAll("[data-"+key+"]")){
        const value=button.dataset[key];
        button.addEventListener("click",attempt(()=>run(value)));
        if(value===params.get(key))active=value;
      }
      run(active);
    }
    ui("word").addEventListener("input",attempt(()=>decode(marked)));
    ui("download").addEventListener("click",attempt(save));
    for(const el of document.querySelectorAll("main button,main input"))el.disabled=false;
  }
  main().catch(fail);
})();
