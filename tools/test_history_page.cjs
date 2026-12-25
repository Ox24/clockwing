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
  const pathOut=out+"/history-";
  const capture=async (id,name)=>{
    if(!offline)await page.locator(id).screenshot({path:pathOut+name+width+".png"});
  };
  const save=async which=>{
    const chosen=page.waitForEvent("download");
    await page.click("#archive");
    const file=await chosen;
    assert.equal(file.suggestedFilename(),"clockwing-history.zip");
    const artifact=pathOut+which+"-"+(offline?"offline":width);
    await file.saveAs(artifact);
    assert.ok(fs.statSync(artifact).size>10000);
    if(offline||width!==1440)
      assert(fs.readFileSync(artifact).equals(fs.readFileSync(pathOut+which+"-1440")));
    await checkText("#saved",/Prepared inputs/);
  };
  const open=async query=>{
    await page.goto(base+"history.html"+query);
    await page.waitForSelector("#older:enabled,#failure:not(:empty)");
    assert.equal(await page.textContent("#failure"),"");
    await fit();
  };
  await open("");
  await checkText("#listing .hl .spec",/^history$/);
  for(const [id,file] of [["#listing","difference.cw"],["#manifest","trend.route"]])
    assert.equal(await page.textContent(id),read("projects/trend/"+file).trimEnd());
  await checkText("#clause",/Compiler check passed/);
  await checkText("#verdict",/Admitted under/);
  await checkText("#report",/input history ≤ 1978 us/);
  await checkText("#contrast",/Rising to Falling/);
  await checkText("#equation",/2,515 − 537 = 1,978 µs.*2,515 − 1,537 = 978 µs/);
  await checkText("#restartStatus",/8 WebAssembly calls matched/);
  await checkText("#restart",/3 · Sequence.*Unknown\n4 · Ok · Trend.Unknown\n5 · Ok · Trend.Rising\n6 · Late.*Unknown\n7 · Ok · Trend.Unknown\n8 · Ok · Trend.Stable/);
  assert.equal(await page.locator("#recovery tr").count(),4);
  await checkText("#recovery tr:last-child",/classify4OkRising7/);
  await checkText("#trace",/classify,2,2410,2,2,3,978,978,Ok,2,0,2423,2515,1,3,1978,978/);
  await capture(".events-top","code");
  await capture("#data","inputs");
  await capture("#loss","reset");
  await save("default");
  await preset("depth",0);
  await checkText("#clause",/cannot establish history 0/);
  await checkText("#listing",/history 0/);
  assert(await page.isDisabled("#archive"));
  await preset("limit",1977);
  await checkText("#verdict",/History limit exceeded/);
  await checkText("#reason",/1978 us exceeds 1977 us/);
  await capture("#limits","rejected");
  await preset("depth",1);
  assert(await page.isDisabled("#archive"));
  await preset("limit",1978);
  assert(await page.isEnabled("#archive"));
  for (const [old,label] of [[0,"Rising"],[116,"Stable"],[140,"Stable"],[255,"Falling"]]){
    await preset("byte",old);
    await checkText("#bOut",new RegExp("^"+label+"$"));
    assert.equal(await page.inputValue("#older"),String(old));
  }
  await preset("byte",116);
  await page.press("#older","ArrowLeft");
  await checkText("#bOut",/^Rising$/);
  await checkText("#bDiff",/^\+13$/);
  await preset("byte",140);
  await page.press("#older","ArrowRight");
  await checkText("#bOut",/^Falling$/);
  await checkText("#bDiff",/^−13$/);
  if(width===1440){
    await page.evaluate(()=>{
      const sample=document.getElementById("older");
      for(let n=0;n<256;n++){
        sample.value=n;sample.dispatchEvent(new Event("input"));
        const answer=n<116?"Rising":n>140?"Falling":"Stable";
        if(document.getElementById("bOut").textContent!==answer||document.getElementById("aOut").textContent!=="Rising")
          throw Error("Unexpected result at "+n);
      }
    });
  }
  await preset("byte",140);
  await save("edited");
  await open("?history=0&byte=128&limit=1977");
  await checkText("#bOut",/^Stable$/);
  await checkText("#bDiff",/^0$/);
  await checkText("#clause",/cannot establish history 0/);
  await checkText("#verdict",/History limit exceeded/);
  assert(await page.isDisabled("#archive"));
  await open("?history=9&byte=999&limit=9");
  await checkText("#bOut",/^Falling$/);
  assert(await page.isEnabled("#archive"));
  assert.deepEqual(errors,[]);
  assert.deepEqual(remote,[]);
  await page.close();
  console.log(offline?"offline":"web",width,"history contracts, data age, loss, WASM restart and both exports");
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
