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
  page.setDefaultTimeout(base.startsWith("https:")?30000:6000);
  const errors=[],remote=[];
  page.on("pageerror",err=>errors.push(err.message));
  page.on("request",r=>{if(r.url().startsWith("http")&&!r.url().startsWith(base))remote.push(r.url())});
  const fit=async()=>{
    const size=await page.evaluate(()=>[document.body.scrollWidth,innerWidth]);
    assert.ok(size[0]<=size[1],String(size));
  };
  await page.goto(base+"events.html");
  await page.waitForSelector("#setup:enabled");
  assert.match(await page.textContent("#verdict"),/51,960 ns/);
  assert.match(await page.textContent("#traceStatus"),/8 arrivals/);
  assert.equal(await page.locator("#bounds tr").count(),2);
  assert.equal(await page.locator("#bars .strip").count(),2);
  assert.equal(await page.textContent("#report"),read("dist/events/streams/schedule.txt"));
  assert.equal(await page.textContent("#manifest"),read("events/streams.cws").trimEnd());
  const arrival=async text=>{await page.fill("#arrivals",text);await fit()};
  const traceTime=()=>page.locator("#timeline tr").last().locator("td").last().innerText();
  await fit();
  if(!offline) {
    await page.screenshot({path:out+"/fifo"+width+".png"});
    await page.locator("#admission-test").screenshot({path:out+"/fifo-model"+width+".png"});
    await page.locator("#replay").screenshot({path:out+"/fifo-trace"+width+".png"});
  }
  await page.locator("summary").last().click();
  assert.equal(await page.locator("#sources pre").count(),3);
  assert.equal(await page.locator("#sources pre").nth(1).textContent(),read("programs/packets.cw"));
  await fit();
  await page.locator("summary").last().click();
  await page.click("#early");
  assert.match(await page.innerText("#traceStatus.issue"),/1 ns too early/);
  assert.equal(await page.locator("#timeline tr").count(),0);
  assert(await page.isDisabled("#archive"));
  for (const [text,why] of [["0 1 3001 1",/3000/],["0 1 1000 23013",/23012/],
      ["0 1\n10 1",/too early/],["#",/empty event trace/],["<img src=x>",/line 1/],["",/at least one/]]){
    await arrival(text);
    assert.match(await page.innerText("#traceStatus.issue"),why);
    assert(await page.isDisabled("#archive"));
  }
  await arrival("0 1\n0 0");
  assert.equal(await traceTime(),"51,960");
  await page.fill("#setup","-1");
  assert.equal(await page.innerText("#verdict"),"Admission refused");
  assert(await page.isDisabled("#archive"));
  await page.click("[data-demo=late]");
  assert.match(await page.innerText("#rationale"),/deficit 1 ns/);
  assert(await page.isHidden("#admitted"));
  assert.equal(await page.textContent("#report"),"");
  assert(await page.isDisabled("#archive"));
  await page.click("[data-demo=edge]");
  assert.match(await page.innerText("#verdict"),/57,948 ns/);
  assert.equal(await traceTime(),"57,948");
  assert.match(await page.innerText("#bounds"),/35,000/);
  await page.click("[data-demo=base]");
  await page.click("#reset");
  assert.equal(await page.inputValue("#arrivals"),read("events/arrivals.txt"));
  await arrival("9007199254740993 0\n9007199254740993 1");
  assert.match(await page.innerText("#timeline"),/9,007,199,254,740,993/);
  await page.click("[data-demo=edge]");
  const archive=page.waitForEvent("download");
  await page.click("#archive");
  const file=await archive;
  assert.equal(file.suggestedFilename(),"clockwing-events.zip");
  const artifact=out+"/events-"+(offline?"offline":width);
  await file.saveAs(artifact);
  assert.ok(fs.statSync(artifact).size>200000);
  if(offline||width!==1440)
    assert(fs.readFileSync(artifact).equals(fs.readFileSync(out+"/events-1440")));
  assert.match(await page.innerText("#saved"),/Proof inputs prepared/);
  await arrival("0 0\n1 0");
  assert.equal(await page.innerText("#saved"),"");
  assert(await page.isDisabled("#archive"));
  assert.deepEqual(errors,[]);
  assert.deepEqual(remote,[]);
  await page.close();
  console.log(offline?"offline":"web",width,"two handlers, FIFO, edge, refusal, replay and export");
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
