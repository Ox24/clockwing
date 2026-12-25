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
  const pathOut=out+"/recovery-";
  const save=async key=>{
    const chosen=page.waitForEvent("download");
    await page.click("#download");
    const file=await chosen;
    assert.equal(file.suggestedFilename(),"clockwing-restart.zip");
    const archive=pathOut+key+"-"+(offline?"offline":width)+".zip";
    await file.saveAs(archive);
    assert.ok(fs.statSync(archive).size>500);
    if(offline||width!==1440)
      assert(fs.readFileSync(archive).equals(fs.readFileSync(pathOut+key+"-1440.zip")));
    await checkText("#saved",/README\.txt/);
  };
  const open=async query=>{
    await page.goto(base+"recovery.html"+query);
    await page.waitForSelector("#word:enabled,#failure:not(:empty)");
    assert.equal(await page.textContent("#failure"),"");
    await fit();
  };
  const capture=async (id,name)=>{
    if(!offline)await page.locator(id).screenshot({path:pathOut+name+width+".png"});
  };
  const codes=async id=>page.locator(id+" tr td:last-child").allTextContents();
  const results=async expected=>assert.deepEqual(await codes("#decoded"),expected);
  const scope=async expected=>assert.deepEqual(
    await page.locator("#stateRows tr:nth-child(2) td").allTextContents(),expected.map(String));
  const field=async value=>page.fill("#word",String(value));
  await open("");
  assert(read("projects/decoder/decode.cw").includes(await page.textContent("#listing")));
  assert.equal(await page.locator("#listing .kw").filter({hasText:"restart"}).count(),1);
  await results(["More","More","More","Done(300)"]);
  await checkText("#byteLog",/172, 2, 0/);
  await checkText("#byteLog",/3 · Ok · Token\.More\n4 · Ok · Token\.Done\(300\)/);
  await scope([15,7,100,100]);
  await checkText("#states",/restart\s+l\.child\.prev = 7/);
  assert(!/l\.saved = 3/.test(await page.textContent("#states")));
  assert.deepEqual(await codes("#messagesTable"),["—","—","+1","—","−4"]);
  await checkText("#rxLog",/Status\.Gap, change: none/);
  await capture(".events-top","intro");
  await capture("#stream","decoder");
  await capture("#messages","receive");
  await save("default");
  await preset("mark","no");
  await results(["More","More","Overflow","Idle"]);
  for(const [word,result] of [[0,"Overlong"],[1,"Done(32767)"],[3,"Done(65535)"],[4,"Overflow"],[127,"Overflow"]]){
    await field(word);
    await results(["More","More",result]);
    assert.equal(await page.getAttribute("#word","aria-invalid"),"false");
    assert.equal(await page.isDisabled("#download"),false);
  }
  await field(3);
  await preset("branch","neither");await scope([15,15,100,100]);
  await preset("event","half");
  await checkText("#rxLog",/Status\.Ambiguous.*\n3 · Ok · .*Status\.Hold/);
  await save("half");
  await preset("event","edge");
  await checkText("#rxLog",/2 · Ok · .*some\(240\)/);
  await checkText("#messageNote",/350 µs deadline exactly/);
  await preset("branch","parent");await scope([3,7,100,100]);
  await checkText("#states",/restart\s+l\.saved = 3/);
  await preset("mark","yes");
  await field(0);await results(["More","More","Done(0)"]);
  await save("edge");
  await preset("branch","both");await scope([3,7,100,100]);
  assert.equal((await page.textContent("#states")).match(/restart/g).length,2);
  await preset("event","late");
  await checkText("#rxLog",/2 · Late.*Status\.Fault.*\n3 · Ok · .*Status\.First/);
  await field(65535);await results(["More","More","More","More","Done(65535)"]);
  await save("late");
  await preset("mark","no");
  await results(["More","More","Overflow","Idle","Idle"]);
  for(const value of ["","-1","1.5","65536"]){
    await field(value);
    assert(await page.isDisabled("#download"));
    await checkText("#hint",/Enter an integer/);
    await results([]);
    await preset("event","gap");
    assert(await page.isDisabled("#download"));
  }
  await field(128);
  await preset("mark","yes");
  await results(["More","More","More","Done(128)"]);
  await open("?word=65535&mark=no&branch=both&event=half");
  await results(["More","More","Overflow","Idle","Idle"]);
  await scope([3,7,100,100]);
  await checkText("#rxLog",/Status\.Ambiguous/);
  await open("?word=-1&mark=__proto__&branch=constructor&event=unknown");
  await results(["More","More","More","Done(300)"]);
  await scope([15,7,100,100]);
  await checkText("#rxLog",/Status\.Gap, change: none/);
  assert.deepEqual(errors,[]);
  assert.deepEqual(remote,[]);
  await page.close();
  console.log(offline?"offline":"web",width,"decoder, nested state, receiver, four replay archives");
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
