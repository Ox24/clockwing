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
const manifest=JSON.parse(read("programs/examples.json"));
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
  const shot=async label=>{
    await fit();
    if(!offline)await page.screenshot({path:out+"/"+label+width+".png",fullPage:true});
  };
  const url=base+"editor.html";
  const click=name=>page.locator("#"+name).click();
  const text=name=>page.textContent("#"+name);
  const output=()=>text("out"), verdict=()=>text("verdict");
  const input=(key,data)=>page.fill("#"+key,data);
  const source=()=>page.inputValue("#code");
  const select=key=>page.selectOption("#example",key);
  const mode=key=>page.click("[data-panel="+key+"]");
  const download=async(key,name)=>{
    const event=page.waitForEvent("download");
    await click(key);
    const file=await event;
    assert.equal(await file.failure(),null);
    const dest=out+"/"+name+"-"+(offline?"offline":width);
    await file.saveAs(dest);
    return fs.readFileSync(dest);
  };
  await page.goto(url);
  await page.waitForSelector("#example:enabled");
  assert.equal(await source(),read("programs/maximum.cw"));
  assert.equal(await page.getAttribute(".preview-strip a","href"),"index.html#caution");
  assert.equal(await output(),"8\n-2");
  await shot("editor");
  await click("trace");
  assert.equal(await verdict(),"Source trace");
  assert.match(await text("stepWhere"),/Call 1 · maximum\.cw · line 1/);
  assert.match(await text("stepLine"),/fn maximum/);
  await click("next");assert.match(await output(),/xs = \[8, -3/);
  await page.locator("#position").press("End");
  assert.match(await output(),/maximum = -2/);
  await click("previous");assert.match(await output(),/ensures/);
  assert.match(await page.locator("#ink .hl").textContent(),/any x/);
  await click("guest");
  assert.match(await output(),/2 · Ok · -2/);
  const original=await source();
  assert.equal((await download("save","source")).toString(),original);
  await mode("contract");await click("compare");
  assert.equal(await verdict(),"Excluded at line 3");
  assert.equal(await text("locate"),"Show line 3");
  await click("locate");
  assert.match(await page.locator("#code").evaluate(e=>e.value.slice(e.selectionStart,e.selectionEnd)),/any x/);
  await input("code",original.replace(/^.*any x.*\n/m,""));
  assert.equal(await output(),"Run a check on the current text.");
  await click("compare");assert.equal(await verdict(),"Alternative permitted");
  await shot("candidate");
  await page.selectOption("#format","packed");await click("compare");
  assert.equal(await verdict(),"Alternative permitted");
  await page.selectOption("#format","typed");
  assert.equal(await page.inputValue("#case"),manifest.maximum.calls[0]);
  await input("code",original.replace("xs[0]","0"));
  await mode("tests");await click("test");
  assert.match(await output(),/Postcondition/);
  await input("code",original.replace("120us","93us"));
  await mode("timing");
  await page.locator("#code").press("Control+Enter");
  assert.match(await output(),/94 us \/ 93 us/);
  await click("proof");assert.equal(await verdict(),"Check failed");
  await input("code",original.replace("120us","94us"));
  await click("time");
  assert.equal(await verdict(),"94 µs ≤ 94 µs");
  await input("host",read("profiles/local.host").replace("jitter 10","jitter 9"));
  await click("time");assert.equal(await verdict(),"93 µs ≤ 94 µs");
  await shot("host");
  await mode("tests");
  await input("tests",read("programs/maximum.cwt")+"\ntest repeated { expect maximum([3; 4]) == 3; }\n");
  await mode("calls");
  await input("calls","maximum([3; 4])\nmaximum([-9, -3, -6, -2])");
  await page.locator("#calls").press("Control+Enter");
  assert.equal(await output(),"3\n-2");
  await click("guest");assert.match(await output(),/2 · Ok · -2/);
  assert.ok((await download("proof","checked")).length>100000);
  await select("motion");
  await click("faults");
  assert.match(await output(),/3 · Ok .*\n4 · Late \(fallback, state reset\).*\n5 · Ok · Motion \{ dx: 5, dy: 6 \}/);
  await shot("late");
  await click("faults");assert.match(await output(),/3 · Ok · Motion \{ dx: 0, dy: 0 \}/);
  await select("varint");await click("explore");
  assert.match(await output(),/65536 admitted/);
  await input("code",(await source()).replace("limit 2","limit 1"));
  await click("explore");assert.match(await output(),/encode\(16384\)/);
  await shot("limit");
  await click("trace");
  assert.equal(await verdict(),"Loop limit exceeded");
  assert.match(await text("stepWhere"),/Call 3 · varint\.cw · line 17/);
  assert.match(await text("stepLine"),/while n >= 128 limit 1/);
  await shot("trace-limit");
  await page.locator("#position").press("End");
  assert.match(await output(),/reset .*Assertion/);
  await input("calls","encode(1)");
  assert(await page.isHidden("#stepper"));
  assert.equal(await page.locator("#ink .hl").count(),0);
  await select("library");await click("explore");
  await page.selectOption("#function","nearest");await click("explore");
  assert.equal(await verdict(),"Limit reached");
  await click("guest");assert.match(await output(),/entry/);
  await select("mailbox");
  await page.selectOption("#file","periodic.cwp");
  assert.ok(await page.locator("#pretty").isHidden());
  await page.selectOption("#file","mailbox.cw");
  assert.ok(await page.locator("#pretty").isVisible());
  await click("trace");
  assert.match(await text("stepWhere"),/mailbox\.cw · line 2/);
  await page.evaluate(()=>{
    const slider=document.getElementById("position");
    for(let i=1;i<=+slider.max;++i){
      slider.value=i;
      slider.dispatchEvent(new Event("input"));
      if(document.getElementById("stepWhere").textContent.includes("storage.cw"))return;
    }
  });
  assert.equal(await page.inputValue("#file"),"storage.cw");
  assert.match(await text("stepLine"),/fn drop_first/);
  await shot("trace-helper");
  await click("guest");assert.match(await output(),/some\(95\)/);
  await page.selectOption("#binding","arrival");
  await page.selectOption("#file","arrival.cw");
  await input("code",(await source()).replace("800us","900us"));
  await mode("timing");await click("time");
  assert.match(await output(),/900 us/);
  await shot("mailbox");
  await page.selectOption("#file","storage.cw");
  const storage=await source();
  await input("code",storage.replace("xs[i]","missing[i]"));
  await click("check");
  assert.match(await output(),/storage\.cw:/);
  assert.ok((await download("sourceZip","unfinished")).length>1000);
  await input("code",storage);
  assert.ok((await download("proof","project")).length>100000);
  await select("maximum");
  assert.equal(await source(),original.replace("120us","94us"));
  assert.match(await page.inputValue("#calls"),/3; 4/);
  await select("search");await mode("contract");await click("finite");
  assert.equal(await verdict(),"Output determined");
  assert.match(await output(),/262144 evaluations/);
  await page.selectOption("#format","packed");await click("finite");
  assert.equal(await verdict(),"Alternative found");
  await select("draft");
  const custom="// <em>comment</em>\nfn twice(x:i16)->i32 {return 2*x;}";
  await input("code",custom);await input("calls","twice(-7)");await click("run");
  assert.equal(await output(),"-14");
  assert.equal(await page.locator("#ink em").count(),0);
  await page.locator("#code").press("Alt+Shift+f");
  assert.equal(await verdict(),"Formatted");
  assert.equal(await source(),"// <em>comment</em>\nfn twice(x: i16) -> i32 {\n    return 2 * x;\n}\n");
  assert.equal(await page.locator("#ink em").count(),0);
  assert.equal(await text("pretty"),"Undo format");
  await click("run"); assert.equal(await output(),"-14");
  await click("pretty");
  assert.equal(await source(),custom);
  await input("code",custom+"{"); await click("pretty");
  assert.equal(await verdict(),"Check failed"); assert.equal(await source(),custom+"{");
  await input("code","fn twice(x:i16)->i32 {}");
  await page.locator("#code").press("Control+End");await page.locator("#code").press("ArrowLeft");
  await page.locator("#code").press("Enter");
  await page.locator("#code").pressSequentially("return x*2;");
  assert.equal(await source(),"fn twice(x:i16)->i32 {\n    return x*2;\n}");
  await click("pretty"); await click("run"); assert.equal(await output(),"-14");
  await mode("tests");
  const compact="test signs{expect twice(-7)==-14;}";
  await input("tests",compact); await click("prettyTests");
  assert.equal(await page.inputValue("#tests"),"test signs {\n    expect twice(-7) == -14;\n}\n");
  await click("test"); assert.equal(await verdict(),"Unit tests passed");
  await shot("format");
  await page.locator("#tests").press("Control+z");
  assert.equal(await page.inputValue("#tests"),compact);
  await mode("calls");
  await input("code","fn keep(x:bool??) -> bool?? ensures {result==x} {return x;} entry keep deadline 3ms fallback none(bool?);");
  await mode("contract");await click("finite");
  assert.equal(await verdict(),"Output determined");
  await page.check("#includeState");await click("finite");
  assert.equal(await verdict(),"Transition determined");
  await page.selectOption("#format","packed");await click("finite");
  assert.equal(await verdict(),"Alternative found");
  assert.match(await output(),/packed outputs and next state/);
  await page.uncheck("#includeState");await click("finite");
  assert.match(await output(),/different packed output values/);
  await fit();
  await page.setInputFiles("#import",["programs/stream.cw","programs/stream.cwt","profiles/local.host"]);
  await page.waitForFunction(()=>document.querySelector("#example").value==="import1");
  await mode("tests");await click("test");assert.equal(await verdict(),"Unit tests passed");
  const project="projects/mailbox/";
  await page.setInputFiles("#import",["types.cw","mailbox.cw","storage.cw","periodic.cw","periodic.cwp","cases.cwt"].map(x=>project+x));
  await page.waitForFunction(()=>document.querySelector("#example").value==="import2");
  await mode("tests");await click("test");assert.equal(await verdict(),"Unit tests passed");
  await fit();
  if (offline || width===1440) {
    await page.goto(url+"?example=search&panel=trace");
    await page.waitForSelector("#example:enabled");
    assert.equal(await verdict(),"Source trace");
    await page.locator("#position").press("Home");
    for(let i=0;i<7;i++)await page.locator("#position").press("ArrowRight");
    assert.match(await output(),/return .*some\(1\)/);
    await shot("trace");
    await page.goto(url+"?example=channel");
    await page.waitForSelector("#example:enabled");
    assert.equal(await output(),manifest.channel.results.join("\n"));
    for (const [key,x] of Object.entries(manifest)) {
      await select(key);
      assert.equal(await output(),x.results.join("\n"));
      await mode("contract");await click("compare");
      if(key!=="maximum")assert.equal(await verdict(),"Matches the implementation",key);
      await mode("tests");await click("test");assert.equal(await verdict(),"Unit tests passed",key);
      await fit();
    }
  }
  assert.deepEqual(errors,[]);
  assert.deepEqual(remote,[]);
  await page.close();
  console.log(offline?"file":"web",width,"editor, examples, mutations, local import and archive passed");
}
async function main(){
  fs.mkdirSync(out,{recursive:true});
  await new Promise(resolve=>server.listen(0,"127.0.0.1",resolve));
  const browser=await chromium.launch({channel:process.env.CHROME_CHANNEL||undefined,headless:true});
  try{
    const url=process.argv[2]||"http://127.0.0.1:"+server.address().port+"/";
    for (const width of [1440,820,390,320]) await check(browser,url,width,false);
    await check(browser,pathToFileURL(path.resolve("dist/offline")).href+"/",1180,true);
    for(const name of ["source","checked","unfinished","project"]){
      const first=fs.readFileSync(out+"/"+name+"-1440");
      for(const size of [820,390,320,"offline"]) {
        assert(first.equals(fs.readFileSync(out+"/"+name+"-"+size)),name+" "+size);
      }
    }
  }finally{await browser.close();}
}
main().catch(e=>{console.error(e);process.exitCode=1;}).finally(()=>server.close());
