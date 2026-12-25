// Compare the native and WebAssembly front ends. Both accept source text.
// No test, manifest or embedded remark is executed as host code.
"use strict";
const fs=require("node:fs");
const path=require("node:path");
const os=require("node:os");
const {execFileSync,spawnSync}=require("node:child_process");
const assert=require("node:assert/strict");
const {loadEngine}=require("../site/engine.js");
const kit=process.argv.includes("--kit");
const read=p=>fs.readFileSync(p,"utf8");
const config=kit? JSON.parse(read("workbench/engine.js").split(";\n",1)[0].slice("window.clockwingOffline=".length))
   : {wasm:fs.readFileSync("site/compiler.wasm").toString("base64"),examples:[]};
const cli=path.resolve(kit ? "." : "target/release",process.platform==="win32"?"clockwing.exe":"clockwing");
const run=(...args)=>execFileSync(cli,args,{maxBuffer:24*1024*1024});
const text=(...args)=>run(...args).toString().replace(/\r\n/g,"\n").trimEnd();
const success=r=>{assert(r.ok,r.text.slice(0,250));return r.text};
const fail=r=>assert(!r.ok,r.text.slice(0,150));

async function main(){
  const engine=await loadEngine(config);
  const {evaluate,units}=engine;
  const examples=JSON.parse(read("programs/examples.json"));
  const host="profiles/local.host";
  const guest = require("../site/run.js");
  const writer = require("../site/evidence.js");
  const script=read("programs/motion.cwr"), motion=read("programs/motion.cw");
  const replay=guest.play(engine,motion,read(host),script);
  assert.equal(replay.frames,text("simulate","programs/motion.cw",host,"programs/motion.cwr","--frames"));
  assert.equal(replay.summary,text("simulate","programs/motion.cw",host,"programs/motion.cwr"));
  assert.deepEqual(replay.statuses,[0,0,0,7,0]);
  assert.match(replay.summary,/Late \(fallback, state reset\)/);
  assert.match(replay.summary,/5 · Ok · Motion \{ dx: 5, dy: 6 \}/);
  const resources=guest.play(engine,read("programs/slots.cw"),read(host),read("programs/slots.cwr"));
  assert.equal(resources.frames,text("simulate","programs/slots.cw",host,"programs/slots.cwr","--frames"));
  assert.equal(resources.summary,text("simulate","programs/slots.cw",host,"programs/slots.cwr"));
  assert.deepEqual(resources.statuses,[0,0,0,0,7,0,0]);
  assert.match(resources.summary,/4 · Ok · some\(0\)\n5 · Late \(fallback, state reset\) · none\n6 · Ok · none\n7 · Ok · none/);
  const credit=read("programs/credit.cw"), ledger=guest.play(engine,credit,read(host),read("programs/credit.cwr"));
  assert.equal(ledger.frames,text("simulate","programs/credit.cw",host,"programs/credit.cwr","--frames"));
  assert.equal(ledger.summary,text("simulate","programs/credit.cw",host,"programs/credit.cwr"));
  assert.deepEqual(ledger.statuses,[0,0,0,0,0,7,0]);
  assert.match(ledger.summary,/1 · Ok · Reply.Need\(2\)\n2 · Ok · Reply.Balance\(3\)\n3 · Ok · Reply.Full/);
  assert.match(ledger.summary,/5 · Ok · Reply.Balance\(2\)\n6 · Late \(fallback, state reset\) · Reply.Unavailable\n7 · Ok · Reply.Balance\(1\)/);
  const pts=examples.motion.calls[0];
  const stamps=["1 2 0 0 10 50","1 2 1 0 10 50","1 1 1 0 10 9","1 1 1 0 10 4294967295","1 1 1 4294967295 10 20"];
  assert.deepEqual(guest.play(engine,motion,read(host),stamps.map(x=>x+" | "+pts).join("\n")).statuses,[1,2,6,7,8]);
  const wrong=(index,value)=>({evaluate(...args){
    const result=evaluate(...args);
    if(args[0]!==41)return result;
    const row=result.text.split("\t");
    row[index]=value;
    return {...result,text:row.join("\t")};
  }});
  assert.throws(()=>guest.play(wrong(6,7),motion,read(host),pts),/fault status/);
  assert.throws(()=>guest.play(wrong(8,"00".repeat(128)),motion,read(host),pts),/output byte/);
  assert.throws(()=>guest.play(engine,motion,read(host),"difference(3)"),/entry/);
  const identity="fn keep(x:bool??) -> bool?? ensures {result==x} {return x;} entry keep deadline 3ms fallback none(bool?);";
  for(const mode of [28,29,43,44]){
    const result=success(evaluate(mode,identity));
    assert.match(result,mode>40?/allows different packed/:/contract determines/);
    assert.ok(result.includes("next state")===[29,44].includes(mode));
  }
  const search=read("programs/search.cw");
  const determined=success(evaluate(28,search)).trimEnd();
  assert.match(determined,/32768 admitted contexts · 90392 permitted assignments · 262144 evaluations/);
  assert.equal(determined,text("contract","programs/search.cw","--finite"));
  assert.match(success(evaluate(43,search)),/different packed output values/);
  const max=read("programs/maximum.cw");
  for(const n of ["8","9","6"]) {
    assert.equal(success(evaluate(40,max,"8,-3,5,2",n)).trimEnd(),
      text("contract","programs/maximum.cw","--case","8,-3,5,2","--candidate",n));
  }
  fail(evaluate(40,max,"8,-3,5,2","32768"));
  const at="motion(Point {x: 2, y: 3})", alternative="Motion {dx: 4, dy: 8}";
  const alt=success(evaluate(42,motion,at,alternative));
  assert.equal(alt,text("contract","programs/motion.cw","--call",at,"--candidate",alternative));
  assert.match(alt,/Excluded at line 18/);
  assert.match(success(evaluate(42,motion.replace(/^.*result\(dx\).*\n/m,""),at,alternative)),/Alternative permitted/);
  fail(evaluate(42,motion,at,"4"));
  for (const [key,x] of Object.entries(examples)) {
    const file="programs/"+key+".cw", trial=success(evaluate(42,read(file),x.calls[0],x.results[0]));
    assert.match(trial,/Matches the implementation/);
    assert.equal(trial,text("contract",file,"--call",x.calls[0],"--candidate",x.results[0]));
  }
  const preview=source=>success(evaluate(42,source,"transfer(Request.Take(3))","Reply.Need(1)"));
  assert.match(preview(credit),/Excluded at line 27/);
  assert.match(preview(credit.replace("target == -missing","target < 0")),/Alternative permitted/);
  for(const payload of ["Reply.Need","Reply.Need(0)","Reply.Need(false)","Reply.Full(2)","Request.Read"])
    fail(evaluate(42,credit,"transfer(Request.Take(3))",payload));
  for (const [pattern,invalid] of [["Take(n) => -n","Take => 0"],["Request.Read => 0","Request.Read(id) => 0"],
                                   ["Reply.Balance(n) =>","Reply.Balance(reply) =>"]])
    fail(evaluate(32,credit.replace(pattern,invalid)));
  const segments=read("programs/segments.cw");
  assert.match(success(evaluate(47,segments)),/offsets\[4\].*budget 28 ops\t28\t/);
  assert.equal(success(evaluate(31,segments,"segment[(2+3)%3]([1, 2], 1, 3)")),
               "some(Span { start: 1, stop: 3 })");
  for (const bad of [segments.replace("4 + 6 * N","4 + 5 * N"),
                     segments.replace("255 * N","2147483647 + N - 1"),
                     segments.replace("N - 1","N - N / (N - 3)"),
                     segments.replace("N + 1","N + 1 / 0"),
                     segments.replace("deadline 300us","deadline 2147483647 + 1us")])
    fail(evaluate(47,bad));
  const trans=read("programs/transpose.cw"), edit=read("programs/edit.cw");
  assert.match(success(evaluate(45,trans,"transpose[2]([[1,2],[3,4]])")),/\tmap\t\[0\] = \[1, 3\]/);
  assert.equal(success(evaluate(31,trans,"twice[2]([[1,2],[3,4]])")),"[[1, 2], [3, 4]]");
  assert.match(success(evaluate(0,trans,read(host))),/158 us \/ 158 us deadline/);
  fail(evaluate(0,trans.replace("158us","157us"),read(host)));
  fail(evaluate(32,"fn f(n:int[0..=4])->[u8;4]{return map i in 0..n{i};}"));
  assert.match(success(evaluate(42,edit,examples.edit.calls[0],"1")),/Alternative permitted/);
  assert.match(success(evaluate(42,edit,examples.edit.calls[0],"0")),/Excluded at line 5/);
  const center=read("programs/center.cw");
  const listing=success(evaluate(47,center)).split("\n");
  assert.equal(listing.length,8);
  assert.match(listing[7],/center\[4\].*\t57\t0\t16\t16\t0\t2\tevery 1000us .* 200us\tcenter\[4\]\(\[0; 4\]\)$/);
  fail(evaluate(47,center.replace("center[4]","center[5]")));
  fail(evaluate(47,center.replace("xs[0]","xs[1]")));
  assert.equal(success(evaluate(31,center,"center[03]([2,-7,0])")),"[3, -6, 1]");
  assert.ok(success(evaluate(45,center,"center[2]([-3,4])")).includes("\tsize\tN = 2"));
  assert.equal(success(evaluate(39,center,"mean[1]")),text("explore","programs/center.cw","mean[1]"));
  const incomplete=max.replace(/^.*any x.*\n/m,"");
  assert.match(success(evaluate(40,incomplete,"8,-3,5,2","9")),/\npermitted\t9\n/);
  assert.equal(guest.play(engine,max.replace("xs[0]","0"),read(host),examples.maximum.calls[1]).statuses[0],10);
  const snapshot={source:max,calls:examples.maximum.calls.join("\n"),host:read(host),tests:read("programs/maximum.cwt")};
  const zip=()=>guest.bundle(engine,snapshot,true,writer);
  assert.deepEqual(zip(),zip());
  assert.throws(()=>guest.bundle(engine,{...snapshot,source:max.replace("120us","93us")},true,writer),/deadline/);
  assert.throws(()=>guest.bundle(engine,{...snapshot,manifest:"source ../bad.cw",files:{}},true,writer));
  for(const [name,example] of Object.entries(examples)){
    const base="programs/"+name;
    const source=read(base+".cw");
    const checks=read(base+".cwt");
    const metadata=success(evaluate(47,source));
    assert.equal(metadata,text("inspect",base+".cw","--rows"));
    const members=metadata.split("\n").map(row=>row.split("\t"));
    assert.equal(members.filter(parts=>parts[9]).length,example.library?0:1);
    for(const entry of members){
      const [row,id,signature,ops,cells,inputs,outputs,pre,post,,call]=entry;
      assert.equal(entry.length,11,name);
      assert.match(source.split("\n")[+row-1],/^\s*fn\b/);
      assert.ok(signature.startsWith(id+"("));
      for(const field of [ops,cells,inputs,outputs,pre,post])assert.match(field,/^\d+$/);
      assert.ok(call.startsWith(id+"("));
      const got=evaluate(31,source,call);
      assert.ok(got.ok || /Precondition|Assertion/.test(got.text),call+" "+got.text);
    }
    const formatted=success(evaluate(46,source));
    const suite=success(evaluate(46,checks));
    assert.equal(formatted,run("fmt",base+".cw").toString());
    assert.equal(suite,run("fmt",base+".cwt").toString());
    assert.equal(success(evaluate(46,formatted)),formatted);
    assert.equal(success(evaluate(46,suite)),suite);
    assert.equal(success(evaluate(36,formatted,suite)),success(evaluate(36,source,checks)));
    if (!example.library) {
      assert.equal(success(evaluate(9,formatted,read(host))),success(evaluate(9,source,read(host))));
    }
    assert.equal(success(evaluate(32,source)),text("check",base+".cw"));
    assert.equal(success(evaluate(31,source,example.calls.join("\n"))),example.results.join("\n"));
    const events=success(evaluate(45,source,example.calls.join("\n")));
    assert.equal(events,text("trace",base+".cw","--frames",...example.calls));
    const commits=events.split("\n").filter(x=>x.includes("\tcommit\t")).map(x=>x.split(" = ")[1]);
    assert.deepEqual(commits,example.results);
    assert.equal(success(evaluate(36,source,checks)),text("test",base+".cw",base+".cwt"));
    fail(evaluate(36,source,checks+"\ntest wrong { refuse undefined(1); }"));
    if (!example.library) {
      const row=guest.play(engine,source,read(host),example.calls.join("\n"));
      assert.deepEqual(row.statuses,example.calls.map(()=>0));
      assert.deepEqual(row.summary.split("\n").map(x=>x.split(" · ")[2]),example.results,name);
    }
  }
  for (const program of ["varint","stream"]){
    const file="programs/"+program+".cw";
    assert.equal(success(evaluate(39,read(file))),text("explore",file));
  }
  fail(evaluate(46, "fn open(x:u8)->u8 {return x;"));
  fail(evaluate(46, "task Legacy period 1000 deadline 100 fresh 100"));
  fail(evaluate(46, "fn keep"+"(".repeat(120)+")".repeat(120)));
  const short=read("programs/varint.cw").replace("limit 2","limit 1");
  const witness=evaluate(39,short);
  fail(witness);
  assert.match(witness.text,/line 16 · loop still active after 1 iteration/);
  assert.match(witness.text,/encode\(16384\)/);
  fail(evaluate(31,short,"encode(16384)"));
  assert.match(evaluate(39,read("programs/frames.cw")).text,/INCONCLUSIVE/);
  const folder="projects/mailbox/";
  const files=Object.fromEntries(fs.readdirSync(folder).filter(n=>n.endsWith(".cw")).map(n=>[n,read(folder+n)]));
  const work=fs.mkdtempSync(path.join(os.tmpdir(),"cw-files-"));
  const tasks=JSON.parse(read("editors/vscode/README.md").split("```json")[1].split("```")[0]).tasks;
  const [matcher]=JSON.parse(read("editors/vscode/package.json")).contributes.problemMatchers;
  const pattern=matcher.pattern, problem=new RegExp(pattern.regexp);
  assert.equal(matcher.fileLocation,"absolute");
  const invalid=path.join(work,"broken module.cw");
  fs.writeFileSync(invalid,"fn read(x:i16)->i32 {\n    return x + missing;\n}\n");
  for (const task of tasks) {
    assert.equal(task.problemMatcher,"$"+matcher.name);
    assert.deepEqual(task.args,[task.group==="test"?"verify":"check","\u0024{file}"]);
    const result=spawnSync(cli,[task.args[0],invalid],{encoding:"utf8"});
    assert.equal(result.status,1);
    const line=result.stderr.split(/\r?\n/)[0];
    const hit=problem.exec(line);
    assert.equal(hit[pattern.file],invalid);
    assert.equal(hit[pattern.line],"2");assert.equal(hit[pattern.column],"16");
    assert.equal(hit[pattern.severity],"error");
    assert.equal(hit[pattern.message],"read · unknown value 'missing'");
  }
  assert.equal(problem.exec("C:\\src folder\\task.cw:1:3: error: expected fn")[1],"C:\\src folder\\task.cw");
  assert.equal(problem.exec("  |        ^~~~~~~"),null);
  fs.unlinkSync(invalid);
  for (const name of ["library","periodic","arrival"]){
    const file=folder+name+".cwp", manifest=read(file);
    const linked=success(units(manifest,files));
    const flat=path.join(work,name+".cw");
    run("link",file,flat);
    assert.equal(read(flat),linked);
    fs.unlinkSync(flat);
    assert.equal(success(evaluate(36,linked,read(folder+"cases.cwt"))),text("test",file,folder+"cases.cwt"));
    fail(units(manifest,{}));
    fail(units(manifest+"\nsource types.cw",files));
    fail(units("source ../a.cw",{"../a.cw":files["types.cw"]}));
    const broken=units(manifest,{...files,"storage.cw":files["storage.cw"].replace("xs[i]","typo[i]")});
    fail(broken);
    assert(broken.text.includes("storage.cw:"));
    if(name==="library"){
      fail(units(manifest,files,read(host)));
      continue;
    }
    const guest=path.join(work,name+".wasm");
    const hex=success(evaluate(9,linked,read(host)));
    run("wasm",file,host,guest);
    assert.equal(hex,fs.readFileSync(guest).toString("hex"));
    const proof=success(units(manifest,files,read(host)));
    assert.equal(proof.trimEnd(),text("attest",file,host,guest,"--lean"));
    assert(proof.includes("namespace ProjectProof"));
    assert.notEqual(proof,success(units(manifest+"# changed\n",files,read(host))));
    fs.unlinkSync(guest);
  }
  fs.rmdirSync(work);
  console.log("The CLI and browser agree on formatting, calls, fault recovery, tests, contract candidates, project files, guest bytes and proof text.");
}
main().catch(e=>{ console.error(String(e).slice(0,500)); process.exitCode=1; });
