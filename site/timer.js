"use strict";
// This module uses the actual compiler and the controller ABI. Strings
// received through query parameters can set integer offsets only.
function offsetParams(search) {
  function read(key,fallback) {
    const value=search.get(key);
    return /^(\d|10)$/.test(value)?Number(value):fallback;
  }
  return [read("first",10),0,read("third",0),read("fourth",10),0];
}

function traceText(u) {
  return "# job received valid age start elapsed present\n"+
    u.map((value,i)=>[i,i,1,0,value,value+96,i<4?1:0].join(" ")).join("\n")+"\n";
}

function controller(bytes) {
  const guest=new WebAssembly.Instance(new WebAssembly.Module(bytes),{}).exports;
  let job=0;
  return function schedule(offsets) {
    const rows=[];
    for (let i=0;i<5;i++){
      const u=offsets[i];
      if(guest.put(0,Number(i<4))!==0 || guest.begin(job,job,1,0,u)!==0 ||
         guest.finish(u+96)!==0) throw Error("Controller rejected a schedule");
      job=(job+1)>>>0;
      rows.push([guest.get(0),guest.get(1),guest.get(2)]);
    }
    const hit=rows.findIndex(o=>o[1]===1);
    if((hit!==2&&hit!==3)||rows[4][2]!==1)throw Error("Unexpected edge pattern");
    return {rows,hit,latency:1000*hit+offsets[hit]-offsets[0]+106};
  };
}

function census(schedule) {
  const matrix=Array.from({length:11},()=>Array(11).fill(-1));
  let third=0, fourth=0, peak=0, atPeak=0;
  for(let a=0;a<=10;a++)for(let b=0;b<=10;b++)
    for(let c=0;c<=10;c++)for(let d=0;d<=10;d++){
      const {hit,latency}=schedule([a,b,c,d,0]);
      const earlier=matrix[a][c];
      if(earlier!==-1&&earlier!==hit)throw Error("Grid is not sufficient");
      matrix[a][c]=hit;
      if(hit===2)third++;else fourth++;
      if(latency>peak){peak=latency;atPeak=0;}
      if(latency===peak)atPeak++;
    }
  return {matrix,third,fourth,peak,atPeak};
}

if(typeof module!=="undefined"&&module.exports){
  module.exports={controller,census,offsetParams,traceText};
}else if(typeof document!=="undefined"&&document.getElementById("matrix")){
  loadEngine().then(({examples,evaluate})=>{
    const item=examples.find(v=>v.name==="settle");
    const result=evaluate(9,item.source,item.profile);
    if(!result.ok)throw Error("Cannot compile Settle");
    const bytes=Uint8Array.from(result.text.match(/../g),s=>parseInt(s,16));
    const schedule=controller(bytes);
    const counts=census(schedule);
    const fmt=n=>n.toLocaleString("en-US");
    const unit=n=>fmt(n)+" µs";
    const text=(id,value)=>{byId(id).textContent=value;};
    const u=offsetParams(new URLSearchParams(location.search));
    const presets={early:[10,0,10],equal:[5,5,10],worst:[1,0,10]};
    const buttons=[];
    const grid=byId("matrix");
    const extra=byId("fourth");
    const tick=value=>{
      const s=document.createElement("span");
      s.textContent=value;
      s.setAttribute("aria-hidden","true");grid.append(s);
    };
    tick("");
    for(let i=0;i<=10;i++)tick(i);
    for(let a=0;a<=10;a++){
      tick(a);
      for(let c=0;c<=10;c++){
        const key=document.createElement("button");
        const hit=counts.matrix[a][c];
        const description="First +"+a+" µs, third +"+c+" µs. Qualifies on reading "+(hit+1);
        key.className=hit===2?"third":"fourth";
        key.setAttribute("aria-label",description);key.title=description;
        key.textContent=String(hit+1);
        key.onclick=()=>{u[0]=a;u[2]=c;render();};
        key.onkeydown=event=>{
          const move={ArrowLeft:[0,-1],ArrowRight:[0,1],ArrowUp:[-1,0],ArrowDown:[1,0]}[event.key];
          if(!move)return;
          event.preventDefault();
          u[0]=Math.max(0,Math.min(10,a+move[0]));
          u[2]=Math.max(0,Math.min(10,c+move[1]));
          render();buttons[u[0]*11+u[2]].focus();
        };
        grid.append(key);buttons.push(key);
      }
    }
    function render(){
      const {rows,hit,latency}=schedule(u);
      buttons.forEach((b,i)=>{
        const on=i===u[0]*11+u[2];
        b.setAttribute("aria-pressed",String(on));
        b.tabIndex=on?0:-1;
      });
      for(const [name,[a,c,d]] of Object.entries(presets))
        byId(name).setAttribute("aria-pressed",String(a===u[0]&&c===u[2]&&d===u[3]));
      extra.value=u[3];text("fourthValue",unit(u[3]));
      text("selection","First +"+unit(u[0])+" · third +"+unit(u[2])+"\n");
      const span=2000+u[2]-u[0];
      text("qualifies",hit===2?"Qualifies on reading three.":"Wait for reading four.");
      text("reason","The third reading comes "+unit(span)+" after the first. "+
        (span===2000?"That meets the threshold exactly.":span>2000?
        "That clears the threshold by "+unit(span-2000)+".":"That leaves "+unit(2000-span)+" to go."));
      const table=byId("traces");table.replaceChildren();
      rows.forEach(([active,rise,fall],i)=>{
        const row=table.insertRow();
        if(hit===i)row.className="hit";
        for(const label of [String(i+1),unit(u[i]),i===4?"Low":unit(i*1000+u[i]-u[0]),
                         active?"Yes":"No",rise?"Rise":fall?"Fall":"—"]){
          const c=row.insertCell();c.textContent=label;
        }
      });
      text("total",unit(latency));text("slack",unit(3115-latency));
      const params=new URLSearchParams({first:u[0],third:u[2],fourth:u[3]});
      byId("permalink").href="timer.html?"+params;
      byId("transferTimer").href="lab.html?task=settle&file=trace&"+params;
    }
    Object.entries(presets).forEach(([name,[a,c,d]])=>{
      const b=byId(name);b.disabled=false;
      b.onclick=()=>{u[0]=a;u[2]=c;u[3]=d;render();};
    });
    text("population",fmt(counts.third+counts.fourth)+" schedules checked locally");
    text("thirdCount",fmt(counts.third));text("fourthCount",fmt(counts.fourth));
    text("worstCount",fmt(counts.atPeak));
    byId("thirds").style.width=(100*counts.third/(counts.third+counts.fourth))+"%";
    extra.disabled=false;
    extra.oninput=()=>{u[3]=Number(extra.value);render();};
    render();
  }).catch(error=>{
    byId("qualifies").textContent="The controller could not run.";
    byId("reason").textContent="Reload this page or use the offline kit.";
    byId("population").textContent="Experiment unavailable";
    console.error(error);
  });
}
