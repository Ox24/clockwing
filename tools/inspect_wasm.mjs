// Independent structural check on the direct backend's finished Wasm bytes.
// Node 20+, built-ins only. This module never executes its input.
import { readFileSync } from "node:fs";
import { spawnSync } from "node:child_process";
import { pathToFileURL } from "node:url";
import inspectController from "../site/inspector.js";

export function inspect(bytes,proof=false) {
  const template=proof?readFileSync(new URL("../proofs/Wasm.lean",import.meta.url),"utf8"):"";
  return inspectController(bytes,template);
}

function check(path,proofPath){
  const expected=inspect(readFileSync(path),true);
  const supplied=readFileSync(proofPath,"utf8").replaceAll("\r\n","\n");
  if(expected!==supplied)throw Error("Module.lean differs from the certificate regenerated for these bytes");
  const result=spawnSync("lean",["--tstack=65536","--stdin"],{input:expected,encoding:"utf8",timeout:120_000,windowsHide:true});
  if(result.error)throw result.error;
  const output=result.stdout+result.stderr;
  if(result.status!==0||/warning:|error:|sorryAx/.test(output)||
     !["restricted","exact_bytes","counts","scan_bound"].every(name=>output.includes("Artifact."+name))){
    throw Error("Certificate did not check\n"+output.slice(0,2000));
  }
  process.stdout.write("Module bytes and certificate agree.\n"+output);
}
if(process.argv[1]&&pathToFileURL(process.argv[1]).href===import.meta.url){
  try{
    const [path,mode,file,...extra]=process.argv.slice(2);
    if(path&&mode==="--check"&&file&&!extra.length)check(path,file);
    else if(path&&(!mode||mode==="--lean")&&!file){
      const result=inspect(readFileSync(path),mode==="--lean");
      process.stdout.write(mode?result:JSON.stringify(result,null,2)+"\n");
    }else throw Error("expected direct.wasm [--lean | --check Module.lean]");
  }catch(err){
    console.error(err.message);process.exitCode=1;
  }
}
