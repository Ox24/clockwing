"use strict";
// This page specializes the route model to networks/cooling.route. The test
// compares all 750,000 choices with Rust and the independent event calendar.
const routeDemo = (() => {
  const SENSOR = 40;
  const ERROR = 3, JITTER = 10, MIN = 20, MAX = 80;
  function select(read, period, first, response) {
    const job = Math.floor((read - ERROR - response - ERROR - MAX - first) / period);
    const at = first + job * period;
    const earlyNext = at + period - ERROR + MIN;
    const lastRead = read + ERROR + JITTER;
    return {job, at, earlyNext, lastRead, uncertain: earlyNext <= lastRead};
  }

  function plan(middle, last, limit=1940) {
    let atFilter = 0, atFan = 0, gap = 0, history = 0;
    for (let k=0; k<2; k++) {
      const t=middle+750*k;
      const p=select(t,500,SENSOR,38);
      if (p.uncertain) return {outcome:"middle_ambiguous", fault:p, k};
      atFilter=Math.max(atFilter,t-p.at+2*ERROR+48);
    }
    if (atFilter>500) return {outcome:"middle_stale", atFilter};
    const jobs=[];
    for (let k=0; k<3; k++) {
      const t=last+1000*k;
      const f=select(t,750,middle,48);
      if (f.uncertain) return {outcome:"last_ambiguous", atFilter, fault:f, k};
      const p=select(f.at,500,SENSOR,38);
      const age=t-p.at+2*ERROR+46;
      gap=Math.max(gap,t-f.at);
      atFan=Math.max(atFan,age);
      // The filter's previous cell holds the reading from the preceding
      // filter release. Some probe jobs never enter the filter.
      const prior=select(f.at-750,500,SENSOR,38);
      const old=t-prior.at+2*ERROR+46;
      history=Math.max(history,old);
      jobs.push([p.job,prior.job,f.job,k,age,old]);
    }
    const outcome=atFan>940?"last_stale":history>limit?"last_history":"admitted";
    return {outcome,atFilter,atFan,jobs,history,
      separate:atFilter-48+gap+46};
  }

  // This is a fixed-schedule replay. The actual Wasm controllers retain state
  // across invocations. Time is virtual, and each node has its own instance.
  function replay(modules, samples, lost) {
    const nodes=modules.map(m=>new WebAssembly.Instance(m).exports);
    const names=["Probe","Filter","Fan"];
    const periods=[500,750,1000], offsets=[40,200,410], costs=[28,38,36];
    const faults=["Ok","Invalid","Sequence","Input","Arithmetic","Assertion",
                  "Clock","Late","Stale","Precondition","Postcondition"];
    const data=new DataView(new ArrayBuffer(4));
    let inbox=[];
    const result=[];
    for (let i=0; i<nodes.length; i++) {
      const w=nodes[i], events=[];
      let j=0, msg=null;
      for (let k=0; offsets[i]+k*periods[i]<samples.length*500; k++) {
        const nominal=offsets[i]+k*periods[i];
        const start=i?JITTER:0;
        const read=nominal+start+(i?ERROR:-ERROR);
        const end=read+costs[i];
        let value=samples[k], expected=0, received=0, origin=k, valid=true;
        if (i) {
          while (j<inbox.length && inbox[j].arrival<=read) msg=inbox[j++];
          expected=select(nominal,periods[i-1],offsets[i-1],costs[i-1]+JITTER).job;
          received=msg?.k ?? 0;
          value=msg?.value ?? 0;
          valid=expected>=0 && msg!=null && msg.origin!==null;
          origin=valid && received===expected ? msg.origin : null;
        }
        const age=origin===null?0:read-(SENSOR+origin*500-ERROR);
        data.setInt32(0,value,true);
        for (let b=0;b<4;b++) if (w.put(b,data.getUint8(b))) throw Error("Input write refused");
        if (w.begin(expected,received,Number(valid),age,start)) throw Error("Scan refused");
        const fault=w.finish(start+costs[i]-10);
        if (!faults[fault]) throw Error("Unexpected controller status");
        for (let b=0;b<4;b++) data.setUint8(b,w.get(b));
        const output=data.getInt32(0,true);
        const dropped=i===0 && k===lost;
        result.push({node:names[i],job:k,nominal_us:nominal,expected:i?expected:"-",
          received:i && msg?received:"-",origin:origin??"-",guard_age_us:origin===null?"-":age+costs[i],
          actual_age_us:origin===null?"-":end-(SENSOR+origin*500-ERROR),
          status:faults[fault],output,dropped:Number(dropped)});
        if (!dropped) events.push({k,origin:fault===0?origin:null,value:output,arrival:end+MAX});
      }
      inbox=events;
    }
    return result;
  }

  // Formula (12) in the note, proved in proofs/Cooling.lean. Count the
  // admissible rows separately from painting the individual calendar cells.
  function count(limit) {
    const cap=Math.min(388,limit-1552);
    let total=0;
    for (let a=124;a<=196;a++) total+=6*Math.max(0,Math.min(253,cap-a)-133);
    return total;
  }

  function startPage() {
    const el=id=>document.getElementById(id);
    const filter=el("filter"), fan=el("fan"), field=el("field"), canvas=el("map");
    const ctx=canvas.getContext("2d");
    const budget=el("historyLimit"), limit=()=>Number(budget.value);
    const params=new URLSearchParams(location.search);
    for(const [name,input] of [["filter",filter],["fan",fan],["history",budget]]){
      const value=params.get(name);
      if(/^\d{1,4}$/.test(value) && Number(value)>=Number(input.min) && Number(value)<=Number(input.max))input.value=value;
    }
    const img=ctx.createImageData(1000,750);
    const colors={ok:[0,108,98,255],stale:[233,150,109,255],uncertain:[220,228,218,255]};
    // Keep only the cells whose outcome can change with the history limit.
    const cells=[];
    for (let a=0;a<750;a++) for (let b=0;b<1000;b++) {
      const result=plan(a,b);
      const pixel=4*((749-a)*1000+b);
      if (result.outcome==="admitted") cells.push({pixel,old:result.history});
      else img.data.set(result.outcome.endsWith("stale")?colors.stale:colors.uncertain,pixel);
    }
    function drawMap() {
      const bound=limit();
      let observed=0;
      for (const {pixel,old} of cells) {
        const fits=old<=bound;
        if(fits)observed++;
        img.data.set(fits?colors.ok:colors.stale,pixel);
      }
      const total=count(bound);
      if (total!==observed) throw Error("History formula and map disagree");
      el("total").textContent=total.toLocaleString("en-US")+" of 750,000 fit";
      el("historyTime").textContent=bound.toLocaleString("en-US")+" µs";
      budget.setAttribute("aria-valuetext",el("historyTime").textContent);
      ctx.putImageData(img,0,0);
    }
    drawMap();
    const time=n=>n===undefined?"—":n+" µs";
    const draw=()=>{
      const a=Number(filter.value), b=Number(fan.value);
      const r=plan(a,b,limit());
      const ok=r.outcome==="admitted";
      el("filterTime").textContent=time(a);
      el("fanTime").textContent=time(b);
      filter.setAttribute("aria-valuetext",time(a));
      fan.setAttribute("aria-valuetext",time(b));
      field.style.setProperty("--x",(b+0.5)/10+"%");
      field.style.setProperty("--y",(749.5-a)/7.5+"%");
      el("atFilter").textContent=time(r.atFilter);
      el("atFan").textContent=time(r.atFan);
      el("oldest").textContent=time(r.history);
      el("answer").className=ok?"pass":"fail";
      el("jobs").replaceChildren();
      if (r.fault) {
        const name=r.outcome.startsWith("middle")?"Filter":"Fan";
        el("answer").textContent=name+" can read two generations";
        el("reason").textContent=name+" job "+r.k+" can read as late as "+time(r.fault.lastRead)+
          ". The next message can already arrive at "+time(r.fault.earlyNext)+".";
      } else if (r.atFilter>500) {
        el("answer").textContent="The filter reads an old sample";
        el("reason").textContent="At handoff the sample can be "+time(r.atFilter-500)+
          " beyond the filter’s 500 µs limit. Move the filter phase first.";
      } else if (r.outcome==="last_history") {
        el("answer").textContent="The previous sample is too old";
        el("reason").textContent="The current reading fits. The filter also uses a reading up to "+time(r.history)+
          " old, exceeding the history limit by "+time(r.history-limit())+".";
      } else {
        el("answer").textContent=ok?"Both handoffs fit":"The fan gets old data";
        el("reason").textContent="The fan can publish a command based on a sample "+time(r.atFan)+
          " old. "+(ok?"The earlier reading also fits its "+time(limit())+" limit.":"That exceeds the limit by "+time(r.atFan-940)+".");
      }
      if (r.jobs) {
        for (const [p,prior,f,k,age,old] of r.jobs) {
          const tr=el("jobs").insertRow();
          for (const v of [p+" / "+prior,f,k,age,old]) tr.insertCell().textContent=v;
        }
        el("comparison").textContent="Adding the two separate worst delays gives "+time(r.separate)+
          (r.separate===r.atFan?". Here both occur together.":". They occur on different releases. Following the same sample gives "+time(r.atFan)+".");
      } else {
        const td=el("jobs").insertRow().insertCell();
        td.colSpan=5;td.textContent="No admissible route";
        el("comparison").textContent="Resolve the first timing conflict to see a complete chain.";
      }
    };
    const set=(a,b)=>{filter.value=a;fan.value=b;draw()};
    filter.oninput=fan.oninput=draw;
    budget.oninput=()=>{drawMap();draw()};
    el("tight").onclick=()=>{budget.value=1850;drawMap();draw()};
    el("loose").onclick=()=>{budget.value=1940;drawMap();draw()};
    el("reset").onclick=()=>{budget.value=1940;drawMap();set(200,410)};
    el("fast").onclick=()=>set(164,298);
    el("stale").onclick=()=>set(200,435);
    canvas.onclick=e=>{
      const box=canvas.getBoundingClientRect();
      set(749-Math.floor((e.clientY-box.top)/box.height*750),
          Math.floor((e.clientX-box.left)/box.width*1000));
    };
    draw();
    try {
      const {modules,samples,proof}=window.Cooling;
      if (proof) el("routeProof").href=URL.createObjectURL(new Blob([proof],{type:"text/plain;charset=utf-8"}));
      const compiled=modules.map(str=>new WebAssembly.Module(Uint8Array.from(atob(str),ch=>ch.charCodeAt(0))));
      function display(lost) {
        const rows=replay(compiled,samples,lost?12:-1);
        const job=(name,n)=>rows.find(r=>r.node===name && r.job===n);
        const probe=job("Probe",12), f=job("Filter",8), fan=job("Fan",6);
        const text=(x)=>x?"on":"off";
        el("keep").setAttribute("aria-pressed",String(!lost));
        el("drop").setAttribute("aria-pressed",String(lost));
        el("replayTitle").textContent=fan.status==="Ok"?"The fan uses the new sample":"Same command, different reason";
        el("packet").replaceChildren();
        const item=(name,detail)=>{
          const li=document.createElement("li"),label=document.createElement("b");
          label.textContent=name;li.append(label,detail);el("packet").append(li);
        };
        item("Probe 12",(probe.output/10).toFixed(1)+" °C · "+(probe.dropped?"packet lost":"delivered"));
        item("Filter 8",f.status+" · read "+f.received+", expected "+f.expected+
          (f.status==="Ok"?" · "+(f.output/10).toFixed(1)+" °C":" · reset to 20 °C"));
        item("Fan 6",fan.status+" · "+(fan.status==="Ok"?"command":"fallback")+" "+text(fan.output));
        const next=job("Fan",7), nextFilter=job("Filter",9);
        el("recovery").textContent="At the next fan scan the filter reports "+(nextFilter.output/10).toFixed(1)+
          " °C. Fan 7 returns "+next.status+" and requests "+text(next.output)+".";
      }
      el("keep").onclick=()=>display(false);
      el("drop").onclick=()=>display(true);
      display(true);
      el("keep").disabled=el("drop").disabled=false;
    } catch (e) {
      el("replayTitle").textContent="Replay unavailable. "+e.message;
    }
  }
  return {plan,replay,count,startPage};
})();
if (typeof module!=="undefined") module.exports=routeDemo;
else routeDemo.startPage();
