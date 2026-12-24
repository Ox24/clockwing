"use strict";

const param=new URLSearchParams(location.search);
const text=(id,value)=>{byId(id).textContent=value;};
const urlFor=(options,hash="")=>"domain.html?"+new URLSearchParams(options)+hash;
const tagName=r=>r.selection==="Aperture"?"Setup or hold":r.selection;
const choices=(id,value)=>{const el=byId(id);if([...el.options].some(o=>o.value===value))el.value=value;};
const warn=(id,flag)=>byId(id).classList.toggle("alarm",flag);
const num=v=>v.toLocaleString("en-US");
const compact=(v,unit="µs")=>{
  if(v==="-")return "—";
  const ns=BigInt(v),abs=ns<0n?-ns:ns,part=String(abs%1000n).padStart(3,"0").replace(/0+$/,"");
  return (ns<0n?"−":"")+num(abs/1000n)+(part?"."+part:"")+" "+unit;
};
function save(name,bytes){
  const href=URL.createObjectURL(new Blob([bytes],{type:"text/plain;charset=utf-8"}));
  const link=document.createElement("a");link.href=href;link.download=name;
  link.click();setTimeout(()=>URL.revokeObjectURL(href),1200);
}
function decodeWord(name,hex){
  if(hex==="-")return null;
  const b=i=>Register.byte(hex,i);
  if(name==="limit"){
    const raw=b(11)+256*b(12);
    return {raw,width:16,bits:"11–12",value:String((raw<<16)>>16),owned:65535};
  }
  if(name==="settle"){
    const raw=b(0);
    return {raw,width:8,bits:"0",owned:14,value:(raw&2?"Stable":"Waiting")+(raw&4?" · rise":raw&8?" · fall":"")};
  }
  const raw=b(5);
  return {raw,width:8,bits:"5",owned:12,value:raw&4?"Open":"Inhibit"};
}
function paintWord(name,hex,role){
  const data=decodeWord(name,hex);
  const ref=data||decodeWord(name,"00".repeat(16));
  const box=byId(role+"Bits");
  box.replaceChildren();
  text("address","Byte"+(ref.width===16?"s ":" ")+ref.bits+"   /   Bits "+(ref.width-1)+" → 0");
  if(role==="offer")text("sentWord",data?data.value+" · 0x"+data.raw.toString(16).padStart(ref.width/4,"0"):"No write");
  else text("seenWord",data?data.value+" · 0x"+data.raw.toString(16).padStart(ref.width/4,"0"):"Unknown");
  for(let i=ref.width-1;i>=0;i--){
    const cell=document.createElement("span"),own=(ref.owned>>i)&1;
    cell.className=own?"owned":"other";
    cell.textContent=data?String((data.raw>>i)&1):"–";
    cell.title="Bit "+i+(own?" · output":" · preserved");
    box.append(cell);
  }
  box.setAttribute("aria-label",data?"Bits "+box.textContent:"No known value");
}
function describe(name,r,s){
  const pair=name==="diverter"||name==="rank";
  const what=decodeWord(name,r.selected_image)?.value;
  const cause={
    WorkingCounter:"The working counter was "+s.wc+" instead of "+({diverter:6,rank:6,settle:3,limit:4})[name]+", so the controller selected its fallback.",
    Generation:"The snapshot carries a different job or session. The controller resets its state.",
    Link:"The link health check failed. The controller staged the fallback.",
    "SourceGeneration(1)":"The axis sample has the wrong generation. The whole scan falls back.",
    "Resolution(0)":"The microsecond clock would qualify the timer early. The nanosecond observer reset it.",
    "Response(0)":"The reserved handoff could miss the 3,115 µs limit. The controller reset the timer.",
    Work:"The controller exceeded the preparation allowance. It made no offer.",
    Locked:"The publisher remains locked until a supervisor starts a new session."
  }[r.detail];
  let header,tail;
  if(r.selection==="Held"){
    header="Job "+r.selected_job+" still controls the output.";
    tail=(r.transport==="Lost"?"The write was lost. ":"")+"The register retained "+what+
      (r.marker==="Match"?". This older job has the same parity.":".");
  }else if(r.selection==="Aperture"){
    header="The latch is uncertain.";
    tail="A write arrived inside the setup or hold interval. The observation cannot establish which value the device sampled.";
  }else if(r.selection==="Tied"){
    header="Two arrivals tie.";
    tail="The last two eligible writes have the same timestamp. Their final order is unknown.";
  }else if(r.selection==="Initial"){
    header="No write has settled.";
    tail="The initial register value is unknown. A local command tells us nothing about the initial device state.";
  }else if(r.selection==="Future"){
    header="A later job arrived first.";
    tail="The register already contains job "+r.selected_job+". Check job identity and clock alignment.";
  }else if(r.offer!=="Ok"){
    header="The fallback arrived.";
    tail="The device selected this job’s fallback. Its command carries no claim about sample age.";
  }else if(r.handoff!=="Ok"){
    header="The handoff failed its check.";
    tail="The register still selected the command. A late receipt locks future offers and cannot undo a write.";
  }else{
    header=pair?(what==="Open"?"The open command arrived.":"The inhibit command arrived."):
      name==="limit"?"The device selected "+what+".":what+".";
    tail=r.transport==="Outside"?"The transport delay was outside the stated interval. This write still settled in time.":
      name==="limit"?"The controller clamps a signed input to the supplied limits. The selected word begins at byte 11.":
      name==="settle"?"The delay and edge bits share an input byte. The adapter preserves bits 0 and 4 through 7.":
      name==="rank"?"Separate counters label each use of Open and Inhibit. Both wrap after six.":
      "The device selected the current command. Compare its sample age with the 420 µs limit.";
  }
  if(name==="settle" && r.detail==="Resolution(0)" && s.read_ns==="2000001")tail="Only 1,999,999 ns elapsed. The next valid scan starts a new high interval.";
  if(name==="settle" && r.detail==="Response(0)" && s.read_ns==="6010000")tail="The latest allowed handoff would be 3,115,999 ns after the first high.";
  text("chosen",header);
  text("why",[cause,tail].filter(Boolean).join(" "));
}
function replay(engine){
  let d,name,original,raw,rows,input,period,delay;
  const works=byId("fixture"),job=byId("job"),csv=byId("csv");
  const preset=()=>works.value;
  const active=()=>rows[Number(job.value)];
  function select(index){
    job.value=String(index);
    const r=active(),obs=input[index],epoch=BigInt(r.job)*BigInt(period)*1000n;
    const time=t=>t==="-"?"—":compact(BigInt(t)-epoch);
    for(const button of byId("jump").children)button.setAttribute("aria-pressed",button.dataset.index===job.value);
    paintWord(name,r.shadow,"offer");paintWord(name,r.selected_image,"seen");
    const rest=r.issues.split("|").filter(s=>s!==r.selection).join(" / ");
    text("verdict","Job "+r.job+" · "+tagName(r)+(rest?" · "+rest:""));
    warn("verdict",r.issues!=="Ok");
    let flight="No handoff";
    if(obs.handoff_ns!=="-")flight=obs.arrival_ns==="-"?"Lost in transit":
      "Arrived at "+time(obs.arrival_ns);
    text("flight",flight);
    byId("flight").className=obs.arrival_ns==="-"?"missing":"";
    const note=name==="settle"?"Output bits 1, 2 and 3 share byte 0 with the sensor.":name==="limit"?
      "Signed 16-bit word · little endian, high byte shown first.":"Bit 3 inhibits. Bit 2 opens. Only these bits of byte 5 carry commands.";
    text("decode",note);
    text("sentAt",time(obs.handoff_ns));text("usedAt",time(obs.latch_ns));text("age",compact(r.age_upper_ns));
    warn("age",r.issues.includes("Age"));
    warn("sentAt",r.handoff!=="Ok");warn("usedAt",r.latch!=="Ok");
    text("diagnostic",name==="diverter"?"Marker bit":name==="rank"?"Counter value":"Offer");
    text("marked",name==="diverter"?r.marker:name==="rank"?Register.byte(r.selected_image,6)??"—":r.offer);
    warn("marked",name==="diverter"?r.marker!=="Match":r.offer!=="Ok");
    describe(name,r,obs);
    const off=obs.handoff_ns==="-";
    text("wire",off?"No write to send":obs.arrival_ns==="-"?"Deliver this write":"Drop this write");
    byId("wire").disabled=off||csv.value!==raw;
    text("clockNote","Times relative to cycle "+r.job+" · Session "+r.session);
    byId("selectionLink").hidden=raw!==original;
    byId("selectionLink").href=urlFor({case:preset(),job:r.job});
  }
  function apply(log,want){
    const outs=engine.evaluate(20,d.source,d.profile,d.layout,log);
    if(!outs.ok){
      text("audit","Input rejected. The last successful replay is still shown.\n"+outs.text);
      warn("audit",true);
      return false;
    }
    const audit=engine.evaluate(21,d.source,d.profile,d.layout,log);
    raw=log;input=Register.records(raw);rows=Register.records(outs.text);
    text("audit",audit.ok?"Audit passed. Every event met the model checks.":audit.text.trimEnd().split("\n").at(-1));
    warn("audit",!audit.ok);
    byId("detail").value=outs.text;
    csv.value=raw;
    const n=rows.filter(r=>r.issues!=="Ok").length;
    text("summary",n?num(n)+" of "+num(rows.length)+" events flagged":"All "+num(rows.length)+" events passed");
    warn("summary",!!n);
    job.replaceChildren();byId("jump").replaceChildren();
    byId("pickJob").classList.toggle("many",rows.length>16);
    for(const [i,r] of rows.entries()){
      job.add(new Option(r.job+" · "+r.selection,i));
      if(rows.length>16)continue;
      const btn=document.createElement("button");
      btn.type="button";btn.dataset.index=i;btn.textContent=r.job;
      btn.className=r.issues==="Ok"?"normal":"issue";
      btn.title="Job "+r.job+" · "+r.issues.replaceAll("|"," / ");
      btn.setAttribute("aria-label",btn.title);
      btn.onclick=()=>select(i);
      byId("jump").append(btn);
    }
    select(Math.max(0,rows.findIndex(r=>r.job===want)));
    return true;
  }
  function load(want){
    const f=preset();
    name=f==="loss"?"diverter":f==="ticks"?"settle":f;
    d=engine.examples.find(x=>x.name===name);
    const m=engine.evaluate(19,d.source,d.profile,d.layout);
    if(!m.ok)throw new Error(m.text);
    [period,,,,,delay]=m.metrics;
    original=f===name?d.records:d.faults;
    byId("program").href="lab.html?task="+name;
    if(!apply(original,want??({loss:"3",ticks:"2",rank:"8",settle:"3",diverter:"2",limit:"1"})[f]))throw new Error("Missing example");
  }
  works.onchange=()=>load();
  job.onchange=()=>select(Number(job.value));
  byId("restore").onclick=()=>load();
  byId("wire").onclick=()=>{
    const lines=raw.trimEnd().split(/\r?\n/);
    const i=Number(job.value)+1,rec=lines[i].split(",");
    rec[7]=rec[7]==="-"?String(BigInt(rec[6])+BigInt(delay)*1000n):"-";
    lines[i]=rec.join(",");
    if(!apply(lines.join("\n")+"\n",active().job))byId("capture").open=true;
  };
  csv.oninput=()=>{
    text("audit","Edits pending. Replay to update the result.");
    byId("wire").disabled=true;
    warn("audit",false);
  };
  byId("runLog").onclick=()=>apply(csv.value,active().job);
  byId("getInput").onclick=()=>save(preset()+".csv",csv.value);
  byId("getLog").onclick=()=>save(name+"-observation.csv",byId("detail").value);
  for(const key of ["fixture","job","runLog","getInput","getLog","restore"])byId(key).disabled=false;
  choices("fixture",param.get("case"));
  load(param.get("job"));
}

function experiment(engine){
  const grid=byId("score"),cells=[];
  let signals=Register.motif,mask=12;
  function reset(newMask,series=Register.motif){
    signals=series;mask=newMask;paint();
  }
  for(const start of [0,6]){
    const group=document.createElement("div");group.className="half";
    group.setAttribute("role","group");
    group.setAttribute("aria-label","Slots "+(start+1)+" to "+(start+6));
    for(const [j,label] of ["Slot","Sensor","Drop","Issued","Selected","Parity","Rank"].entries()){
      const name=document.createElement("span");name.textContent=label;
      name.className="rowName";group.append(name);
      for(let i=start;i<start+6;i++){
        const cell=document.createElement(j===1||j===2?"button":"span");
        if(j===0)cell.className="slot";
        cell.textContent=String(i+1);
        if(j===1||j===2){
          cell.type="button";cell.id=(j===1?"sensor":"drop")+(i+1);
          cell.setAttribute("aria-label",label+" for slot "+(i+1));
          cell.onclick=()=>{
            if(j===1)signals=signals.slice(0,i)+(signals[i]==="1"?"0":"1")+signals.slice(i+1);
            else mask^=1<<i;
            paint();
          };
        }
        group.append(cell);(cells[i]??=[]).push(cell);
      }
    }
    grid.append(group);
  }
  function paint(){
    const a=Register.losses(engine,mask,false,signals);
    const b=Register.losses(engine,mask,true,signals);
    let loss=0,lastHeld=0;
    const alert=(cell,on)=>cell.classList.toggle("different",on);
    for(let i=0;i<12;i++){
      const [,sense,drop,issued,selected,parity,rank]=cells[i],r=a.rows[i],z=b.rows[i];
      const fallen=!!(mask&(1<<i));
      if(fallen){loss++;lastHeld=i+1;}
      sense.setAttribute("aria-pressed",signals[i]==="1");sense.textContent=signals[i];sense.className="sense";
      drop.setAttribute("aria-pressed",fallen);drop.textContent=fallen?"×":"–";drop.className="drop";
      for(const [cell,value] of [[issued,r.shadow],[selected,r.selected_image]]){
        const open=Register.byte(value,5)===0x85;
        cell.textContent=open?"Open":"Shut";cell.className=open?"opening":"closing";
      }
      alert(selected,issued.textContent!==selected.textContent);
      for(const [cell,t] of [[parity,r],[rank,z]]){
        const expected=Register.byte(t.shadow,6),actual=Register.byte(t.selected_image,6);
        cell.textContent=String(actual);cell.title="Expected "+expected+" · observed "+actual;
        cell.className="count";
        alert(cell,expected!==actual);
      }
    }
    text("nPlain",num(a.commands));text("nParity",num(a.marked));text("nRank",num(b.marked));
    text("lossTitle",!loss?"Every write arrived.":a.firstCommand?"The first command mismatch is at slot "+a.firstCommand+".":
      (loss===1?"One loss leaves":loss+" losses leave")+" every command unchanged.");
    const isolated=lastHeld>0&&a.rows[lastHeld-1].marker==="Match";
    const note=loss?"The alternating bit first flags slot "+a.firstMarker+"."+
      (isolated?" At slot "+lastHeld+" it matches again despite a loss.":""):
      "Could a loss have produced exactly the same observations?";
    text("lossNote",note+(b.marked===1?" The three counter bits and commands identify the whole delivery pattern.":
      " Even with the three counter bits, "+num(b.marked)+" patterns fit. A command and its tag have repeated."));
    byId("lossLink").href=urlFor({signal:signals,mask},"#observe");
  }
  const presets={plain:[0],double:[12],blocked:[2],constant:[127,"000000000000"]};
  for(const [id,p] of Object.entries(presets)){
    byId(id).disabled=false;byId(id).onclick=()=>reset(...p);
  }
  const v=param.get("mask"),x=param.get("signal");
  if(/^\d{1,4}$/.test(v)&&Number(v)<=4095)mask=Number(v);
  if(/^[01]{12}$/.test(x))signals=x;
  paint();
}

function schedule(engine){
  const unit=byId("unit"),target=byId("offset"),u=byId("uncertain"),delay=byId("delay");
  const task=name=>engine.examples.find(v=>v.name===name);
  let d,layout,metrics,profile;
  const run=mode=>engine.evaluate(mode,d.source,profile,layout);
  function paint(){
    const x=Number(target.value),noise=Number(u.value),upper=Number(delay.value);
    layout=Register.adjust(d.layout,x,noise,upper);
    const assertion=run(19);
    metrics=assertion.metrics;
    if(!Number.isFinite(metrics[0]))throw new Error(assertion.text);
    const [period,phase,response,oldest,min,,setup,hold,,,due,age,first,last,center,ceiling]=metrics;
    const left=first+noise,right=last-noise;
    const feasible=left<=right;
    text("offsetNow",x+" µs");text("uncertainNow","±"+noise+" µs");text("delayNow",upper+" µs");
    text("admission",assertion.ok?"Admitted under assumptions":"Rejected at the device");
    warn("admission",!assertion.ok);
    text("tolerance",feasible?left===right?"Only "+left+" µs fits.":"Choose "+left+"–"+right+" µs.":"No offset fits.");
    const why=assertion.ok?"The maximum response with a movable latch is "+ceiling+" µs.":
      assertion.text.split("REJECTED · ").at(-1).replaceAll(" us"," µs").replace(/^./,s=>s.toUpperCase())+".";
    text("budget","The CPU needs up to "+response+" µs from release. "+why);
    for(const [id,v] of [["after",x-left],["hold",phase+period+min-hold-1-x-noise],
                         ["due",phase+due-x-noise],["fresh",oldest+age-x-noise]]){
      text(id,(v>0?"+":v<0?"−":"")+num(Math.abs(v))+" µs");
      warn(id,v<0);
    }
    const a=Math.max(0,Math.min(x,left,right)-8),b=Math.max(x,left,right)+8;
    const pos=y=>100*(y-a+.5)/(b-a+1)+"%";
    text("minOffset",a);text("maxOffset",b);
    const band=byId("possible");
    band.style.left=100*(left-a)/(b-a+1)+"%";
    band.style.width=100*Math.max(0,right-left+1)/(b-a+1)+"%";
    byId("needle").style.left=pos(x);
    byId("best").disabled=!feasible||x===center;
    byId("getDevice").disabled=byId("getDriver").disabled=!assertion.ok;
    byId("timingLink").href=urlFor({unit:unit.value,at:x,u:noise,max:upper},"#slot");
  }
  function reset(initial){
    d=task(unit.value==="stock"?"rank":unit.value);
    profile=unit.value==="stock"?task("diverter").profile:d.profile;
    layout=d.layout;
    const m=run(19).metrics;
    target.min=Math.max(0,m[8]-120);target.max=m[8]+120;
    delay.min=m[4];delay.max=m[5]+54;
    for(const [el,key,v] of [[target,"at",m[8]],[u,"u",m[9]],[delay,"max",m[5]]]){
      const raw=param.get(key);
      el.value=initial&&/^\d{1,3}$/.test(raw)&&+raw>=+el.min&&+raw<=+el.max?raw:v;
    }
    paint();
  }
  for(const element of [target,u,delay])element.oninput=paint;
  for(const key of ["offset","uncertain","delay","unit","getLayout","resetTiming"])byId(key).disabled=false;
  unit.onchange=()=>reset(false);
  byId("resetTiming").onclick=()=>reset(false);
  byId("best").onclick=()=>{target.value=metrics[14];paint();};
  byId("getLayout").onclick=()=>save(d.name+".domain",layout);
  for(const [button,mode,file] of [["getDevice",22,"Device.lean"],["getDriver",23,"controller.rs"]]){
    byId(button).onclick=()=>{
      const output=run(mode);if(output.ok)save(file,output.text);
    };
  }
  choices("unit",param.get("unit"));
  reset(true);
}

loadEngine().then(engine=>{
  if(window.localTracking)byId("tracking").href=URL.createObjectURL(
    new Blob([window.localTracking],{type:"text/plain;charset=utf-8"}));
  replay(engine);
  experiment(engine);
  schedule(engine);
  byId("startStatus").hidden=true;
  const target=location.hash;
  if(["#observe","#slot","#evidence"].includes(target))byId(target.slice(1)).scrollIntoView();
}).catch(e=>{
  text("startStatus","Experiment unavailable. Open the complete offline kit or reload the published page. "+e.message);
  warn("startStatus",true);
  console.error(e);
});
