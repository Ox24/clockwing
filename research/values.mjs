// Compare contract determinacy at the source and storage boundaries.
// This oracle decodes products and options into ordinary JS values. It
// does not use writer indices, activation masks or compiler type data.
import assert from "node:assert/strict";
import {createHash} from "node:crypto";
import {mkdtempSync,readFileSync,rmdirSync,unlinkSync,writeFileSync} from "node:fs";
import {tmpdir} from "node:os";
import {join,resolve} from "node:path";
import {createRequire} from "node:module";
import {execFileSync} from "node:child_process";

const kit=process.argv.includes("--kit"), read=file=>readFileSync(file,"utf8");
const {loadEngine}=createRequire(import.meta.url)("../site/engine.js");
const config=kit? JSON.parse(read("workbench/engine.js").split(";\n",1)[0].slice("window.clockwingOffline=".length))
   : {wasm:readFileSync("site/compiler.wasm").toString("base64"),examples:[]};
const {evaluate}=await loadEngine(config);
const cli=resolve(kit?".":"target/release",process.platform==="win32"?"clockwing.exe":"clockwing");

const bit={ty:"bool",init:"false",width:1,read: take=>take()===1};
const option=t=>({
  ty:t.ty+"?",init:"none("+t.ty+")",width:t.width+1,
  read(take){
    const tag=take(), value=t.read(take);
    return tag===1?{some:value}:null;
  }
});
const pair=t=>({
  ty:"["+t.ty+"; 2]",init:"["+t.init+"; 2]",width:t.width*2,
  read:take=>[t.read(take),t.read(take)]
});
const record={
  ty:"Message",init:"Message { flag:false, data:none(bool) }",width:3,
  read:take=>({flag:bit.read(take),data:option(bit).read(take)})
};
function decode(type,fields){
  let i=0;
  const result=type.read(()=>fields[i++]);
  assert.equal(i,fields.length);
  return JSON.stringify(result);
}

function example(t,state,weak){
  const decl=t.ty.includes("Message")?"struct Message { flag: bool, data: bool? }\n":"";
  const sig="fn trial(x: "+t.ty+") -> "+t.ty+"\n";
  const entry="entry trial deadline 3ms fallback "+t.init+";\n";
  if(!state){
    // Mutation keeps the outer tag but leaves a present value unspecified.
    const relation=weak?"(result == "+t.init+") == (x == "+t.init+")":"result == x";
    return decl+sig+"    ensures { "+relation+" }\n{ return x; }\n"+entry;
  }
  return decl+sig+"    ensures { result == saved }\n"+(weak?"":"    ensures { after(saved) == x }\n")+
    "{\n    state saved: "+t.ty+" = "+t.init+";\n    let prior = saved;\n    saved = x;\n    return prior;\n}\n"+entry;
}

const work=mkdtempSync(join(tmpdir(),"clockwing-values-"));
const file=join(work,"check.cw");
const command=(...args)=>execFileSync(cli,["contract",file,...args],{encoding:"utf8",timeout:40000}).replace(/\r\n/g,"\n").trimEnd();
const caseRows=[];
const views=[
  ["value",28,[]], ["transition",29,["--state"]],
  ["packed",43,["--packed"]], ["packedTransition",44,["--state","--packed"]]
];
function study(t,state=false,weak=false){
  const code=example(t,state,weak);
  writeFileSync(file,code);
  const run=(mode,ctx="")=>{
    const r=evaluate(mode,code,ctx);
    assert(r.ok,r.text+"\n"+code);
    return r.text.trimEnd();
  };
  const n=t.width, width=state?n*2:n, count=2**width;
  assert(count<=256);
  const fixed=Object.fromEntries(views.map(([name])=>[name,true]));
  let allowed=0;
  const fingerprint=createHash("sha256");
  for(let i=0;i<count;i++){
    const ctx=Array.from({length:width},(_,k)=>(i>>k)&1);
    const programmed=state?[...ctx.slice(n),...ctx.slice(0,n)]:ctx;
    const value=decode(t,programmed.slice(0,n));
    const update=state?decode(t,programmed.slice(n)):null;
    const table=run(30,ctx.join(","));
    if(i===0 || i===count-1)assert.equal(command("--case",ctx.join(",")),table);
    const [header,...lines]=table.split("\n");
    assert.equal(header.split("\t").length,width+1);
    assert.equal(lines.length,count);
    let initial=0;
    const assignments=new Set();
    for(const row of lines){
      const [status,...parts]=row.split("\t");
      const data=parts.map(Number);
      assert.equal(data.length,width);
      assert(data.every(x=>x===0 || x===1));
      assignments.add(parts.join(","));
      const same=parts.join(",")===programmed.join(",");
      const result=decode(t,data.slice(0,n)), equivalent=result===value;
      const after=state?decode(t,data.slice(n)):null;
      const permitted=!state && weak
        ? (result==="null")===(value==="null")
        : equivalent && (weak || after===update);
      const expected=same?"program":permitted?"permitted":"excluded at line ";
      assert(status.startsWith(expected),code+"\n"+ctx+" -> "+row);
      if(same)initial++;
      fingerprint.update(ctx+"|"+data+"|"+Number(permitted)+"\n");
      if(!permitted)continue;
      allowed++;
      fixed.value &&= equivalent;
      fixed.transition &&= equivalent && update===after;
      fixed.packed &&= programmed.slice(0,n).join(",")===data.slice(0,n).join(",");
      fixed.packedTransition &&= same;
    }
    assert.equal(assignments.size,count);
    assert.equal(initial,1);
  }
  for(const [name,mode,args] of views){
    const finite=run(mode);
    assert.equal(finite,command(...args,"--finite"));
    for(const answer of [finite,command(...args)]){
      const phrase=fixed[name]?"The contract determines":"The contract allows different";
      assert(answer.startsWith(phrase),code+name+"\n"+answer);
    }
    if(fixed[name]){
      assert(finite.includes(count+" admitted contexts · "+allowed+" permitted assignments · "+count**2+" evaluations"));
    }
  }
  caseRows.push({type:t.ty,state,weak,contexts:count,rows:count**2,allowed,fixed,
    source_sha256:createHash("sha256").update(code).digest("hex"),relation_sha256:fingerprint.digest("hex")});
  console.log(t.ty,!state?(weak?"outer tag only":"identity"):weak?"history without update clause":"history",count**2,allowed);
}

try{
  let nested=bit;
  for(let d=0;d<=7;d++){
    study(nested);
    nested=option(nested);
  }
  for(const t of [option(pair(bit)),pair(option(bit)),option(pair(option(bit))),record,option(record),pair(record)])
    study(t);
  for(const t of [option(bit),option(option(bit)),option(pair(option(bit))),option(record)])
    study(t,false,true);
  for(const t of [bit,option(bit),option(option(bit)),pair(option(bit)),record]){
    study(t,true);
    study(t,true,true);
  }
}finally{
  unlinkSync(file);
  rmdirSync(work);
}
const total=k=>caseRows.reduce((n,r)=>n+r[k],0);
const result={cases:caseRows.length,contexts:total("contexts"),rows:total("rows"),permitted:total("allowed"),
  classifications:caseRows.length*views.length,
  determined:Object.fromEntries(views.map(([name])=>[name,caseRows.filter(r=>r.fixed[name]).length])),
  records:caseRows};
const report="research/results/values.json";
if(process.argv.includes("--check"))assert.deepEqual(result,JSON.parse(read(report)));
else writeFileSync(report,JSON.stringify(result,null,2)+"\n");
console.log(result.rows,"assignments and",result.classifications,"typed and packed decisions agree.");
