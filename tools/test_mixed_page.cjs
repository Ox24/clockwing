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
  await page.goto(base+"mixed.html");
  await page.waitForSelector("#setup:enabled");
  const checkText=async(id,re)=>assert.match(await page.textContent(id),re);
  const preset=async name=>{await page.click("[data-plan="+name+"]");await fit()};
  const capture=async (id,name)=>{
    if(!offline)await page.locator(id).screenshot({path:out+"/mixed-"+name+width+".png"});
  };
  const save=async what=>{
    const chosen=page.waitForEvent("download");
    await page.click("#archive");
    const file=await chosen;
    assert.equal(file.suggestedFilename(),"clockwing-"+what+".zip");
    const artifact=out+"/"+what+"-"+(offline?"offline":width);
    await file.saveAs(artifact);
    assert.ok(fs.statSync(artifact).size>200000);
    if(offline||width!==1440)
      assert(fs.readFileSync(artifact).equals(fs.readFileSync(out+"/"+what+"-1440")));
    await checkText("#saved",/Proof inputs prepared/);
  };
  await checkText("#outcome",/Admitted under/);
  await checkText("#traceStatus",/12 releases/);
  assert.equal(await page.locator("#timeline tr").count(),12);
  assert.equal(await page.locator("#bounds tr").count(),3);
  assert.equal(await page.locator(".shares .bar").count(),3);
  assert.equal(await page.textContent("#listing"),read("events/mixed.cws"));
  assert.equal(await page.textContent("#report"),read("dist/events/mixed/schedule.txt"));
  await checkText("#bounds",/80,428/);
  await fit();
  if(!offline)await page.screenshot({path:out+"/mixed"+width+".png"});
  await capture("#admission","admitted");
  await capture("#replay","trace");
  for(const name of ["center","frames","stream"]){
    await page.click("[data-file="+name+"]");
    assert.equal(await page.textContent("#listing"),read("programs/"+name+".cw"));
    assert.equal(await page.getAttribute("#openSource","href"),"editor.html?example="+name);
    await fit();
  }
  await page.click("#reverse");
  await checkText("#timeline tr:first-child",/center/);
  await page.fill("#arrivals","0 2");
  await checkText("#traceStatus",/missing periodic/);
  assert(await page.isDisabled("#archive"));
  await page.click("#reset");
  await page.fill("#setup","5994");
  await checkText("#bounds",/35,000/);
  await page.fill("#setup","5995");
  await checkText("#reason",/deficit 2 ns/);
  assert(await page.isDisabled("#archive"));
  await preset("unknown");
  await checkText("#reason",/deficit 684 ns/);
  await checkText("#traceStatus",/No guarantee/);
  await preset("partial");
  await checkText("#report",/\[4672, 26744, 26012\]/);
  await checkText("#bounds",/57,428/);
  await save("mixed");
  await page.fill("#phase","1000");
  assert(await page.isDisabled("#archive"));
  assert.equal(await page.innerText("#saved"),"");
  await checkText("#outcome",/Invalid deployment/);
  await preset("miss");
  await checkText("#outcome",/Deadline miss demonstrated/);
  await checkText("#reason",/at least 2 ns/);
  assert(await page.isHidden("[data-file=frames]"));
  assert(await page.isVisible("#lateDetail"));
  assert(await page.isHidden("#admitted"));
  await capture("#admission","miss");
  await capture("#replay","late");
  await checkText("#commands",/--witness trial\/events\/tie.txt/);
  await page.click("#reverse");
  await checkText("#outcome",/No guarantee/);
  assert(await page.isDisabled("#archive"));
  await page.click("#reset");
  await page.fill("#setup","100000");
  await checkText("#outcome",/No guarantee/);
  await page.fill("#setup","100001");
  await save("miss");
  await page.fill("#arrivals","0 1\n0 0\n1000000 1");
  await checkText("#traceStatus",/missing periodic/);
  assert(await page.isDisabled("#archive"));
  await preset("base");
  await checkText("#outcome",/Admitted/);
  assert.equal(await page.textContent("#report"),read("dist/events/mixed/schedule.txt"));
  await page.goto(base+"mixed.html?case=miss");
  await page.waitForSelector("#archive:enabled");
  await checkText("#outcome",/Deadline miss demonstrated/);
  await fit();
  assert.deepEqual(errors,[]);
  assert.deepEqual(remote,[]);
  await page.close();
  console.log(offline?"offline":"web",width,"mixed admission, phase, missing releases, witness and both exports");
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
