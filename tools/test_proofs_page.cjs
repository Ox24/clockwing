// Launch after tools/site.py. No site data goes to a third party.
// Pass the public base URL as the first argument to test the published build.
"use strict";
const {chromium}=require("playwright");
const fs=require("node:fs"),path=require("node:path"),http=require("node:http");
const assert=require("node:assert/strict");
const {pathToFileURL}=require("node:url");
const root=path.resolve("dist/public"), out="tmp/screens";
const mime={".html":"text/html; charset=utf-8",".css":"text/css",".js":"text/javascript",".json":"application/json",
  ".png":"image/png",".svg":"image/svg+xml",".wasm":"application/wasm",".pdf":"application/pdf"};
const server=http.createServer((req,res)=>{
  const name=path.resolve(root,"."+new URL(req.url,"http://localhost").pathname);
  if(!name.startsWith(root+path.sep)||!fs.existsSync(name)||!fs.statSync(name).isFile()){
    res.writeHead(404);res.end();return;
  }
  res.setHeader("Content-Type",mime[path.extname(name)]||"application/octet-stream");
  fs.createReadStream(name).pipe(res);
});
const read=file=>fs.readFileSync(file,"utf8");
async function check(browser,base,width,offline) {
  const page=await browser.newPage({viewport:{width,height:900},acceptDownloads:true});
  if(offline)await page.context().setOffline(true);
  page.setDefaultTimeout(base.startsWith("https:")?45000:18000);
  const errors=[],remote=[];
  page.on("pageerror",err=>errors.push(err.message));
  page.on("request",r=>{if(r.url().startsWith("http")&&!r.url().startsWith(base))remote.push(r.url())});
  const fit=async()=>{
    const size=await page.evaluate(()=>[document.body.scrollWidth,innerWidth]);
    assert.ok(size[0]<=size[1],String(size));
  };
  const checkText=async(id,re)=>assert.match(await page.textContent(id),re);
  const preset=async(key,value)=>{
    const selector="[data-"+key+"='"+value+"']";
    await page.click(selector);
    assert.equal(await page.getAttribute(selector,"aria-pressed"),"true");
    await fit();
  };
  const pathOut=out+"/proofs-";
  const capture=async (id,name)=>{
    if(!offline)await page.locator(id).screenshot({path:pathOut+name+width+".png"});
  };
  const save=async key=>{
    const chosen=page.waitForEvent("download");
    await page.click("#save");
    const file=await chosen;
    assert.equal(file.suggestedFilename(),"clockwing-proofs-"+key+".zip");
    const archive=pathOut+key+"-"+(offline?"offline":width)+".zip";
    await file.saveAs(archive);
    assert.ok(fs.statSync(archive).size>1800);
    if(offline||width!==1440)
      assert(fs.readFileSync(archive).equals(fs.readFileSync(pathOut+key+"-1440.zip")));
    await checkText("#saved",/README\.txt/);
  };
  const open=async query=>{
    await page.goto(base+"proofs.html"+query);
    await page.waitForSelector("#compile:enabled,#failure:not(:empty)");
    assert.equal(await page.textContent("#failure"),"");
    await fit();
  };
  await open("");
  for(const name of ["pixel","elapsed","wire"]){
    await preset("file",name);
    assert.equal(await page.textContent("#listing"),read("projects/wire/"+name+".cw").trimEnd());
    const href=await page.getAttribute("#open","href");
    assert.ok(href.includes(name==="wire"?"file=wire.cw":"example="+name));
  }
  await capture(".events-top","intro");
  const checkPlan=async (n,answer,tests="8 checks passed")=>{
    await checkText("#summary",new RegExp((10-n)+" fresh · "+n+" reused"));
    assert.equal(await page.locator("#members .reuse").count(),n);
    assert.equal(await page.locator("#members tr").count(),5);
    assert.equal(await page.textContent("#tests"),tests);
    assert.equal(await page.textContent("#timing"),answer);
    assert.equal(await page.textContent("#failure"),"");
    if(n)await checkText("#reason",/126 tokens through 4 definitions/);
    await checkText("#raw",/clockwing-plan\t1\t/);
    await fit();
  };
  await checkPlan(4,"106 µs / 120 µs");
  await save("source");
  await page.check("#fresh");
  await checkPlan(0,"106 µs / 120 µs");
  await save("source-fresh");
  await page.uncheck("#fresh");
  await preset("change","comment");
  await checkPlan(4,"106 µs / 120 µs");
  assert.match(await page.inputValue("#library"),/^\/\/ Each word/);
  await save("comment");
  await preset("change","contract");
  await checkPlan(0,"142 µs / 120 µs");
  await checkText("#conclusion",/22 µs/);
  await save("contract");
  await capture("#plan","postcondition");
  await preset("change","invalid");
  await checkPlan(0,"118 µs / 120 µs","Failed");
  await checkText("#conclusion",/Assertion/);
  await save("invalid");
  await preset("change","deadline");
  await checkPlan(4,"106 µs / 105 µs");
  await checkText("#conclusion",/1 µs/);
  assert.match(await page.inputValue("#entry"),/105us/);
  await save("deadline");
  await page.fill("#entry","fn broken(");
  await checkText("#summary",/Edits pending/);
  assert.equal(await page.locator("#data").isVisible(),false);
  assert.equal(await page.isDisabled("#save"),true);
  assert.equal(await page.textContent("#raw"),"");
  await page.click("#compile");
  await checkText("#summary",/No assignment/);
  await checkText("#failure",/./);
  assert.equal(await page.isDisabled("#save"),true);
  await page.fill("#entry",read("projects/wire/elapsed.cw").replace("120us","106us"));
  await page.locator("#entry").press("Control+Enter");
  await checkPlan(4,"106 µs / 106 µs");
  await save("custom");
  await page.fill("#library","// <b id='comment-injection'>x</b>\n"+read("projects/wire/wire.cw"));
  await page.click("#compile");
  await checkPlan(4,"106 µs / 106 µs");
  assert.equal(await page.locator("#comment-injection").count(),0);
  await open("?change=comment&fresh=1");
  await checkPlan(0,"106 µs / 120 µs");
  await open("?change=constructor");
  await checkPlan(4,"106 µs / 120 µs");
  for(const name of ["wire","pixel","elapsed"]){
    const key=name==="wire"?"pixel&file=wire.cw":name;
    await page.goto(base+"editor.html?example="+key);
    await page.waitForSelector("#example:enabled");
    assert.equal(await page.inputValue("#code"),read("projects/wire/"+name+".cw"));
    assert.match(await page.textContent("#out"),name==="elapsed"?/\b4\b[\s\S]*65535/:/63488[\s\S]*2081/);
    await page.click('[data-panel="tests"]');
    await page.click("#test");
    await checkText("#out",name==="elapsed"?/8 checks/:/9 checks/);
    await fit();
  }
  assert.deepEqual(errors,[]);
  assert.deepEqual(remote,[]);
  await page.close();
  console.log(offline?"offline":"web",width,"grouped source, timing, edits, seven archives and editor");
}
async function main(){
  fs.mkdirSync(out,{recursive:true});
  await new Promise(resolve=>server.listen(0,"127.0.0.1",resolve));
  const browser=await chromium.launch({channel:process.env.CHROME_CHANNEL||undefined,headless:true});
  try{
    const url=process.argv[2]||"http://127.0.0.1:"+server.address().port+"/";
    for (const width of [1440,820,390,320]) await check(browser,url,width,false);
    await check(browser,pathToFileURL(path.resolve("dist/offline")).href+"/",1180,true);
  }finally{await browser.close();}
}
main().catch(e=>{console.error(e);process.exitCode=1;}).finally(()=>server.close());
