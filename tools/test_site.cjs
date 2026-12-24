// Browser integration tests for real compiled Wasm and the local-file kit.
const {chromium}=require("playwright");
const path=require("node:path");
const http=require("node:http");
const assert=require("node:assert/strict");
const fs=require("node:fs");
const {pathToFileURL}=require("node:url");
const root=path.resolve("dist/public");
const types={".html":"text/html; charset=utf-8",".js":"text/javascript",".css":"text/css",".svg":"image/svg+xml",".wasm":"application/wasm",".png":"image/png",".json":"application/json",".pdf":"application/pdf"};
const server=http.createServer((req,res)=>{
  const name=path.resolve(root,"."+new URL(req.url,"http://localhost").pathname);
  if(!name.startsWith(root+path.sep)||!fs.existsSync(name)||!fs.statSync(name).isFile()){res.writeHead(404);res.end();return}
  res.setHeader("Content-Type",types[path.extname(name)]||"application/octet-stream");fs.createReadStream(name).pipe(res);
});
const screens="tmp/screens";
fs.mkdirSync(screens,{recursive:true});
async function check(browser,base,width,offline){
  const page=await browser.newPage({viewport:{width,height:900},acceptDownloads:true});
  page.setDefaultTimeout(base.startsWith("https:")?30000:6000);
  const errors=[];
  page.on("pageerror",e=>errors.push(String(e)));
  const fit=async()=>{
    assert.equal(await page.evaluate(()=>document.documentElement.scrollWidth>innerWidth),false,"horizontal overflow at "+width);
    assert.ok(await page.evaluate(()=>[...document.images].every(i=>i.complete&&i.naturalWidth>0)),"image load failed");
  };
  await page.goto(base+"index.html");
  await page.waitForSelector("#verdict.pass");
  await page.waitForSelector("#claimResult.pass");
  assert.match(await page.innerText("#claimWhy"),/16 transitions/);
  await fit();
  assert.equal(await page.locator("#window").textContent(),"115–291 µs");
  if(!offline)await page.screenshot({path:screens+"/home"+width+".png",fullPage:true});
  await page.click("#neverClaim");
  assert.match(await page.innerText("#claimResult"),/after 2 scans/);
  assert.match(await page.innerText("#secondSample"),/fallback/);
  await fit();
  await page.click("#readyClaim");
  assert.equal(await page.innerText("#secondSample"),"Open");
  const slide=async(id,value)=>page.locator("#"+id).evaluate((el,n)=>{el.value=n;el.dispatchEvent(new Event("input"));},value);
  await slide("phase",114);
  assert.match(await page.locator("#verdict").innerText(),/too late/);
  await slide("phase",292);
  assert.match(await page.locator("#verdict").innerText(),/expire/);
  await slide("skew",104);
  assert.equal(await page.locator("#best").isDisabled(),true);
  await slide("step",10);
  assert.match(await page.locator("#verdict").innerText(),/deadline/);
  await page.click("#reset");await page.click("#best");
  assert.equal(await page.inputValue("#phase"),"203");
  await page.click("#transfer");
  await page.waitForSelector("#status.pass");
  await page.click("[data-file=profile]");
  assert.match(await page.inputValue("#profile"),/phase 203/);
  await page.click("#reset");await page.click("#run");
  assert.match(await page.innerText("#rows"),/Sequence/);
  await fit();
  if(!offline)await page.screenshot({path:screens+"/lab"+width+".png",fullPage:true});
  await page.click("[data-file=bus]");
  await page.click("#run");
  assert.equal((await page.textContent("#report")).trim(),fs.readFileSync("dist/diverter/capture.txt","utf8").trim());
  assert.match(await page.innerText("#rows"),/axis.Timestamp/);
  await fit();
  await page.fill("#bus",(await page.inputValue("#bus")).replace("2/1960/0001","2/1960/0011"));
  await page.click("#run");
  assert.match(await page.textContent("#report"),/2 Ok - 240 89/);
  await page.click("[data-file=source]");
  await page.click("#prove");assert.match(await page.innerText("#report"),/16 transitions/);
  const initial=await page.inputValue("#source");
  await page.fill("#source",initial.replace("assert !open || (ready && !blocked)","assert !open"));
  await page.click("#prove");assert.match(await page.innerText("#report"),/after 2 scans/);
  await page.fill("#source","task X");await page.click("#check");
  assert.match(await page.innerText("#report"),/line 1/);
  for(const name of ["level","envelope","limit","thermal","diverter"]){
    await page.selectOption("#example",name);
    assert.equal(await page.isVisible("[data-file=bus]"),name==="diverter");
    await page.waitForSelector("#status.pass");
    await page.click("#run");
    assert.equal((await page.textContent("#report")).trim(),fs.readFileSync("dist/"+name+"/replay.txt","utf8").trim());
  }
  for(const [mode,file] of [[6,"Timing.lean"],[3,"Scan.lean"],[2,"scan.smt2"],[4,"listing.txt"],[7,"task.rs"],[9,"direct.wasm"],[10,"Module.lean"]]){
    await page.selectOption("#artifact",String(mode));
    const [download]=await Promise.all([page.waitForEvent("download"),page.click("#export")]);
    assert.equal(download.suggestedFilename(),file);
    assert.deepEqual(fs.readFileSync(await download.path()),fs.readFileSync("dist/diverter/"+file));
  }
  await page.goto(base+"lab.html?task=diverter&file=bus");
  await page.waitForSelector("#bus");
  assert.match(await page.innerText("#rows"),/eye.Session/);
  assert.equal(await page.innerText("#run"),"Run capture");
  await fit();
  if(!offline)await page.screenshot({path:screens+"/bus"+width+".png",fullPage:true});
  await page.goto(base+"lab.html?task=diverter&claim=never");
  await page.waitForSelector("#status.fail");
  assert.match(await page.innerText("#report"),/after 2 scans/);
  await page.click("#reset");await page.click("#prove");
  assert.match(await page.innerText("#report"),/16 transitions/);
  await page.goto(base+"route.html");
  await page.waitForSelector("#answer.pass");
  await page.waitForSelector("#drop:enabled");
  assert.equal(await page.textContent("#atFan"),"922 µs");
  assert.match(await page.innerText("#comparison"),/1172/);
  assert.match(await page.innerText("#packet"),/Sequence/);
  assert.match(await page.innerText("#recovery"),/49.9/);
  await fit();
  if(!offline)await page.screenshot({path:screens+"/route"+width+".png",fullPage:true});
  await page.click("#keep");
  assert.match(await page.innerText("#packet"),/delivered/);
  assert.match(await page.innerText("#recovery"),/74.9/);
  await page.click("#drop");
  assert.match(await page.innerText("#packet"),/Invalid/);
  await page.click("#tight");
  assert.match(await page.innerText("#answer"),/previous sample is too old/);
  assert.match(await page.innerText("#total"),/5,166/);
  assert.equal(await page.textContent("#oldest"),"1922 µs");
  await page.click("#fast");
  await page.waitForSelector("#answer.pass");
  assert.equal(await page.textContent("#atFan"),"810 µs");
  assert.equal(await page.inputValue("#filter"),"164");
  await slide("historyLimit",1809);
  assert.equal(await page.textContent("#total"),"0 of 750,000 fit");
  await page.locator("#historyLimit").press("ArrowRight");
  await page.waitForSelector("#answer.pass");
  assert.equal(await page.textContent("#total"),"6 of 750,000 fit");
  await page.click("#loose");
  assert.equal(await page.textContent("#total"),"41,214 of 750,000 fit");
  await page.click("#stale");
  assert.match(await page.innerText("#answer"),/old data/);
  await slide("fan",300);
  assert.match(await page.innerText("#answer"),/read two generations/);
  await page.click("#reset");
  await slide("fan",428);
  assert.equal(await page.textContent("#atFan"),"940 µs");
  assert.equal(await page.textContent("#oldest"),"1940 µs");
  await page.locator("#fan").press("ArrowRight");
  assert.match(await page.innerText("#answer"),/old data/);
  await page.click("#map");
  await fit();
  const [proof]=await Promise.all([page.waitForEvent("download"),page.click("#routeProof")]);
  assert.deepEqual(fs.readFileSync(await proof.path()),fs.readFileSync("dist/networks/Route.lean"));
  assert.equal(await page.getAttribute('.study-box a.button','href'),"clockwing-routes.pdf");
  if(!offline){
    const [citation]=await Promise.all([page.waitForEvent("download"),page.click('a[href="route-citation.bib"]')]);
    assert.deepEqual(fs.readFileSync(await citation.path()),fs.readFileSync("paper/route-citation.bib"));
  }
  await page.goto(base+"route.html?filter=164&fan=298&history=1810");
  await page.waitForSelector("#answer.pass");
  assert.equal(await page.textContent("#total"),"6 of 750,000 fit");
  assert.equal(await page.textContent("#oldest"),"1810 µs");
  assert.deepEqual(errors,[]);
  console.log(offline?"offline":"web",width,"passed");
  await page.close();
}

async function main(){
  await new Promise(resolve=>server.listen(0,"127.0.0.1",resolve));
  const browser=await chromium.launch({channel:process.env.CHROME_CHANNEL||undefined,headless:true});
  try{
    const url=process.argv[2]||"http://127.0.0.1:"+server.address().port+"/";
    for(const width of [1440,820,390,320])await check(browser,url,width,false);
    await check(browser,pathToFileURL(path.resolve("dist/offline")).href+"/",1180,true);
  }finally{await browser.close()}
}
main().catch(e=>{console.error(e);process.exitCode=1}).finally(()=>server.close());
