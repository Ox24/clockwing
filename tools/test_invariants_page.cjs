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
  const pathOut=out+"/invariant-";
  const save=async key=>{
    const chosen=page.waitForEvent("download");
    await page.click("#save");
    const file=await chosen;
    assert.equal(file.suggestedFilename(),"clockwing-invariant-"+key+".zip");
    const archive=pathOut+key+"-"+(offline?"offline":width)+".zip";
    await file.saveAs(archive);
    assert.ok(fs.statSync(archive).size>500);
    if(offline||width!==1440)
      assert(fs.readFileSync(archive).equals(fs.readFileSync(pathOut+key+"-1440.zip")));
    await checkText("#saved",key==="wrong"?/two-call test/:/compiler report/);
  };
  const open=async query=>{
    await page.goto(base+"invariants.html"+query);
    await page.waitForSelector("#sample:enabled,#failure:not(:empty)");
    assert.equal(await page.textContent("#failure"),"");
    await fit();
  };
  const capture=async (id,name)=>{
    if(!offline)await page.locator(id).screenshot({path:pathOut+name+width+".png"});
  };
  const labels=async expected=>assert.deepEqual(await page.locator("#path b").allTextContents(),expected);
  await open("");
  assert.equal(await page.textContent("#listing"),read("projects/rolling/page.cw").trimEnd());
  await checkText("#report",/6 cases · 4 admitted · 2 excluded/);
  await labels(["0","1","0"]);
  const ratios=await page.evaluate(()=>{
    function luminance(css){
      const [r,g,b]=css.match(/\d+/g).slice(0,3).map(v=>Number(v)/255)
        .map(n=>n<0.04045?n/12.92:((n+0.055)/1.055)**2.4);
      return 0.2126*r+0.7152*g+0.0722*b;
    }
    return Array.from(document.querySelectorAll(".tokens,.tokens span"),node=>{
      let bg=node;
      while(bg&&getComputedStyle(bg).backgroundColor==="rgba(0, 0, 0, 0)")bg=bg.parentElement;
      const a=luminance(getComputedStyle(node).color),b=luminance(getComputedStyle(bg).backgroundColor);
      return (Math.max(a,b)+0.05)/(Math.min(a,b)+0.05);
    });
  });
  assert(Math.min(...ratios)>=4.5,"Code contrast "+Math.min(...ratios));
  await save("working");
  await capture(".events-top","page");
  await preset("variant","wrong");
  await checkText("#report",/slot 17/);
  await checkText("#report",/accept select_page\(true\);\s+accept select_page\(true\);/);
  await labels(["0","1","Reset"]);
  await save("wrong");
  await capture("#preservation","broken");
  await preset("variant","start");
  await checkText("#report",/initial state violates/);
  await labels(["2","—","—"]);
  await save("start");
  await preset("variant","weak");
  const code=await page.textContent("#listing");
  await checkText("#report",/no successful call history/);
  await labels(["0","0","0"]);
  await save("weak");
  await preset("variant","tight");
  assert.equal(await page.textContent("#listing"),code.replace("active != 2","active == 0"));
  await checkText("#report",/6 cases · 2 admitted · 4 excluded/);
  await labels(["0","0","0"]);
  await save("tight");
  await preset("variant","working");
  await checkText("#trace",/4 · Ok · 339\n5 · Ok · 345/);
  await checkText("#caption",/Five WebAssembly calls matched/);
  await capture("#recovery","guest");
  const sample=async value=>page.locator("#sample").evaluate((el,n)=>{
    el.value=n;el.dispatchEvent(new Event("input",{bubbles:true}));
  },value);
  if(width===1440){
    const checked=await page.locator("#sample").evaluate(el=>{
      for(let v=0;v<=255;v++){
        el.value=v;el.dispatchEvent(new Event("input",{bubbles:true}));
        if(el.disabled||!document.querySelector("#trace").textContent.endsWith("5 · Ok · "+(288+v)))return v;
      }
      return 256;
    });
    assert.equal(checked,256);
  }
  await sample(0);
  await checkText("#trace",/4 · Ok · 282\n5 · Ok · 288/);
  await sample(255);
  await checkText("#trace",/4 · Ok · 537\n5 · Ok · 543/);
  await preset("gate",117);
  await checkText("#trace",/4 · Late .* · 0\n5 · Ok · 23/);
  await sample(0);
  await checkText("#effect",/starts with zeros/);
  await open("?version=wrong&sample=89&gate=117");
  await labels(["0","1","Reset"]);
  await checkText("#trace",/rolling\[4\]\(89\)/);
  await checkText("#trace",/4 · Late .* · 0\n5 · Ok · 23/);
  await open("?version=constructor&sample=999&gate=170");
  await labels(["0","1","0"]);
  await checkText("#trace",/4 · Ok · 339\n5 · Ok · 345/);
  assert.deepEqual(errors,[]);
  assert.deepEqual(remote,[]);
  await page.close();
  console.log(offline?"offline":"web",width,"invariant variants, reachable failure, guest reset, five exports");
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
