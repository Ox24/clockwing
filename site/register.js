"use strict";
// The browser exercises the same compiler and transport replay as the CLI.
// These examples are small, constructed, unquoted ASCII logs.
const Register = (()=>{
  const motif="111100111100";
  function records(text){
    const [names,...body]=text.trimEnd().split(/\r?\n/);
    const columns=names.split(",");
    return body.map(line=>{
      const fields=line.split(",");
      if(fields.length!==columns.length)throw new Error("Column count changed");
      return Object.fromEntries(columns.map((name,i)=>[name,fields[i]]));
    });
  }

  function lossLog(header,mask,rank,signals){
    const lines=[header];
    for(const [k,signal] of Array.from("0"+signals).entries()){
      const job=k+1,t=job*1000000,put=k===0||!(mask&(1<<(k-1)));
      lines.push([7,job,7,job,t+(rank?168000:200000),t+244000,t+254000,put?t+340000:"-",t+365000,
        3,6,1,1,1,1,1,signal==="1"?"0800010000810000":"0000010000810000",
        "7/"+job+"/"+t+"/1|7/"+job+"/"+(t-40000)+"/1"].join(","));
    }
    return lines.join("\n")+"\n";
  }

  function byte(image,k){
    return image==="-"?null:parseInt(image.slice(2*k,2*k+2),16);
  }

  // At each latch, one can either retain the previous observed value
  // or take the issued one. Count choices that match the observation.
  function compatible(rows,marker){
    const field=image=>image.slice(10,marker?14:12);
    let last=field(rows[0].selected_image),count=1;
    for(const row of rows.slice(1)){
      const seen=field(row.selected_image);
      count*=Number(last===seen)+Number(field(row.shadow)===seen);
      last=seen;
    }
    return count;
  }

  function losses(engine,mask,rank=false,signals=motif){
    const d=engine.examples.find(e=>e.name===(rank?"rank":"diverter"));
    const log=lossLog(d.records.split(/\r?\n/)[0],mask,rank,signals);
    const out=engine.evaluate(20,d.source,d.profile,d.layout,log);
    if(!out.ok)throw new Error(out.text);
    const rows=records(out.text);
    const data=rows.slice(1);
    return {log,rows:data,commands:compatible(rows,false),marked:compatible(rows,true),
      firstCommand:data.findIndex(r=>byte(r.shadow,5)!==byte(r.selected_image,5))+1,
      firstMarker:data.findIndex(r=>byte(r.shadow,6)!==byte(r.selected_image,6))+1};
  }

  function adjust(layout,target,u,max){
    const set=layout.replace(/^latch +\d+ +\d+$/m,"latch "+target+" "+u);
    return max===undefined?set:set.replace(/^(transport +\d+) +\d+$/m,"$1 "+max);
  }

  return {records,losses,byte,adjust,motif};
})();
if(typeof module!=="undefined") module.exports=Register;
