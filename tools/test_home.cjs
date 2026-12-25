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
  const home=base+"index.html";
  await page.goto(home);
  await page.waitForSelector("#runner button:enabled");
  await fit();
  assert.equal((await page.innerText("h1")).replace(/\s+/g," "),"A programming language for hard real-time systems");
  assert.doesNotMatch(await page.innerText("main"),/how much code|when should|\bscans?\b|\bfits?\b/i);
  assert.match(await page.textContent("#observed"),/reference agree/);
  assert(await page.locator("nav a[href='#proof']").isVisible());
  assert(await page.locator("#sample").evaluate(node=>node.scrollWidth<=node.clientWidth+1),
     "The source of the first program overflows at "+width);
  assert.equal(await page.textContent("#sample"),read("programs/maximum.cw").trimEnd());
  assert.equal(await page.textContent("#actual"),"Result   8");
  assert.equal(await page.locator(".opening .secondary").getAttribute("href"),"clockwing-language.pdf");
  assert.equal(await page.locator(".publication .button").getAttribute("href"),"clockwing-language.pdf");
  assert.match(await page.innerText("#caution"),/permitted by applicable law/);
  assert.match(await page.innerText("#caution"),/accept no liability/);
  assert.match(await page.innerText("#caution"),/live machinery/);
  assert.match(await page.textContent("#commands"),/python tools\/review_library.py programs\/maximum.cw/);
  assert.match(await page.textContent("#commands"),/verify programs\/maximum.cw profiles\/local.host --emit maximum-build/);
  assert.match(await page.textContent("#comparison"),/Excluded at line 3/);
  assert.match(await page.textContent("#reason"),/26 µs/);
  assert.equal(await page.locator("#sample .kw").count()>4,true);
  assert.equal(await page.locator("#sample .spec").count()>4,true);
  assert.equal(await page.locator("#fold-source .kw").filter({hasText:/^(fold|with)$/}).count(),2);
  assert.equal(await page.locator("#array-source .kw").filter({hasText:/^map$/}).count(),2);
  const sourceCase=read("projects/window/sequence.cwt").split("\n").slice(1).join("\n").trimEnd();
  assert.equal(await page.textContent("#case-source"),sourceCase);
  assert.equal(await page.locator("#case-source .spec").filter({hasText:/^accept$/}).count(),3);
  assert.equal(await page.locator("#counterexample .filebar a").getAttribute("href"),"editor.html?example=window");
  for(const [choice,regression,clause,answers,reason] of [
    ["fixed","Passed","Passed","9 passed",/current bit/],
    ["lost","Passed","Passed","Failed",/three false/],
    ["original","Failed on call 3","Failed","Failed",/third input/]
  ]){
    const button=page.locator("[data-repair="+choice+"]");
    assert(await button.isEnabled());
    await button.click();
    assert.equal(await button.getAttribute("aria-pressed"),"true");
    assert.equal(await page.innerText("#case-test"),regression);
    assert.equal(await page.innerText("#case-clause"),clause);
    assert.equal(await page.innerText("#case-values"),answers);
    assert.match(await page.innerText("#case-result"),reason);
    assert(await page.evaluate(()=>document.documentElement.scrollWidth<=innerWidth),"Case width "+width);
  }
  if(!offline)await page.locator("#counterexample").screenshot({path:out+"/repair"+width+".png"});
  const arraySource=await page.textContent("#array-source");
  const compact=x=>x.replace(/\s+/g,"");
  const deployed=read("programs/transpose.cw").replace(/^\/\/.*\n/,"").replace(/fn twice\[[\s\S]*?\n\}/,"");
  assert.equal(compact(arraySource),compact(deployed));
  assert.equal(await page.locator("#example option").count(),Object.keys(manifest).length);
  assert(await page.evaluate(()=>[...document.images].every(x=>x.complete&&x.naturalWidth>0)));
  if(!offline){
    await page.screenshot({path:out+"/front"+width+".png"});
    for(const id of ["language","proof","deadlines","design","paper"]){
      await page.locator("#"+id).screenshot({path:out+"/start-"+id+width+".png"});
    }
  }
  for(const [text,pattern] of [["-9,-3,-5,-11",/-3$/],["0,0,0,-1",/ 0$/],
     ["3, 50000, 5, 1",/i16/],["1,2,3",/four integers/],["<img src=x>,2,3,4",/four integers/],
     ["-32768,32767,1,-1",/32767$/]]){
    await page.fill("#values",text);
    assert.match(await page.innerText("#actual"),/Run to check/);
    await page.press("#values","Enter");
    assert.match(await page.textContent("#actual"),pattern);
    await fit();
  }
  for(const [key,example] of Object.entries(manifest)){
    await page.selectOption("#example",key);
    await fit();
    assert.equal(await page.textContent("#listing"),read("programs/"+key+".cw").trimEnd());
    const answers=await page.textContent("#answers");
    for(const value of example.results) assert(answers.includes("→ "+value),answers);
    assert.equal(await page.locator("#openExample").getAttribute("href"),"editor.html?example="+key+"&panel=calls");
  }
  await page.click("[data-clauses='upper']");
  assert.match(await page.innerText("#comparison.issue"),/Alternative permitted/);
  assert.doesNotMatch(await page.innerText("#conditions"),/any x/);
  const contract=await page.locator("#openContract").getAttribute("href");
  await page.click("[data-clauses='both']");
  assert.match(await page.innerText("#comparison"),/Excluded at line 3/);
  await page.click("[data-limit='94']");
  assert.match(await page.innerText("#reason"),/Equality/);
  const starter=await page.locator("a[href*='example=start']").getAttribute("href");
  assert.equal(starter,"editor.html?example=start&panel=tests");
  const exact=await page.locator("#openTiming").getAttribute("href");
  await page.click("[data-limit='93']");
  assert.match(await page.innerText("#admission.issue"),/refused/);
  assert.match(await page.innerText("#reason"),/by 1 µs/);
  await fit();
  const late=await page.locator("#openTiming").getAttribute("href");
  for (const [url,code,verdict] of [
      [starter,/fn distance/,/Ready/],
      [contract,/deadline 120us/,/Alternative permitted/],
      [exact,/deadline 94us/,/94 µs ≤ 94 µs/],
      [late,/deadline 93us/,/Deadline check refused/],
      ["editor.html?example=maximum&panel=timing&limit=1&clauses=upper",/any x in xs/,/94 µs ≤ 120 µs/]]){
    await page.goto(base+url);
    await page.waitForSelector("#example:enabled");
    assert.match(await page.inputValue("#code"),code);
    assert.match(await page.innerText("#verdict"),verdict);
    if(url===contract) assert.doesNotMatch(await page.inputValue("#code"),/any x in xs/);
    await fit();
  }
  await page.goto(home+"#blocks");
  await page.waitForURL(/core\.html#blocks$/);
  assert.deepEqual(errors,[]);
  assert.deepEqual(remote,[]);
  await page.close();
  const plain=await browser.newPage({viewport:{width,height:900},javaScriptEnabled:false});
  if(offline)await plain.context().setOffline(true);
  await plain.goto(home);
  assert.equal(await plain.innerText("#sample"),read("programs/maximum.cw").trimEnd());
  assert.match(await plain.innerText("#caution"),/simulated I\/O/);
  assert(await plain.locator("noscript").count());
  assert.equal(await plain.textContent("#case-source"),sourceCase);
  assert.equal((await plain.textContent("#module-source")).replace(/\s/g,""),read("projects/features/main.cw").replace(/\s/g,""));
  assert.equal(await plain.locator('#modules a[href="editor.html?example=features&panel=functions"]').count(),1);
  assert.equal(await plain.locator('a[href="invariants.html"]').count(),1);
  assert.equal(await plain.locator('a[href="recovery.html"]').count(),1);
  assert.equal(read("projects/fold/decimal.cw").replace(/\s/g,""),(await plain.textContent("#fold-source")).replace(/\s/g,""));
  assert(read("projects/decoder/decode.cw").includes(await plain.textContent("#restart-source")));
  assert.match(await plain.innerText("#sharing"),/58 instructions instead of 82/);
  assert.equal((await plain.textContent("#elapsed-source")).trim(),read("projects/wire/elapsed.cw").trim());
  assert.equal(await plain.locator('#proof-groups a[href="proofs.html"]').count(),1);
  assert.equal((await plain.textContent("#shared-source")).trim(),fs.readFileSync("projects/pulse/pulse.cw","utf8").split("\n\nimport Frames.energy;")[0]);
  const roadmap=plain.locator("nav a[href='roadmap.html']");
  assert(await roadmap.isVisible());
  await roadmap.click();
  await plain.waitForURL(/roadmap\.html$/);
  assert.equal(await plain.innerText("h1"),"Language roadmap");
  assert.equal(await plain.locator("#support article").count(),9);
  assert.equal(await plain.locator("#cycle li").count(),4);
  assert.match(await plain.innerText("#support"),/simulated I\/O/);
  assert.match(await plain.innerText("#next"),/What has to pass/);
  assert.match(await plain.innerText("#next"),/Relationships between histories/);
  assert.match(await plain.innerText("#support"),/27,234 valid calls/);
  assert.match(await plain.innerText("#support"),/4,210,816/);
  assert.equal(await plain.locator('#support a[href="recovery.html"]').count(),1);
  assert.match(await plain.innerText("#support"),/131,072 simulated calls/);
  assert.equal(await plain.locator('#support a[href="proofs.html"]').count(),2);
  assert.match(await plain.innerText("#support"),/88 pairs of programs/);
  assert.match(await plain.innerText("#support"),/35,200 simulated calls/);
  assert.equal(await plain.locator('#support a[href="editor.html?example=pulse&panel=ir"]').count(),1);
  assert.equal(await plain.locator('#support a[href="editor.html?example=windows&panel=ir"]').count(),1);
  assert.match(await plain.innerText("#support"),/2,916 programs/);
  assert.equal(await plain.locator('#support a[href="invariants.html"]').count(),1);
  assert.match(await plain.innerText("#support"),/73,450 jobs across 522 traces/);
  assert.equal(await plain.locator('#support a[href="history.html"]').count(),2);
  assert.match(await plain.innerText("#support"),/67,404 releases across 7,169 traces/);
  assert.equal(await plain.locator('#support a[href="mixed.html?case=miss"]').count(),1);
  assert.match(await plain.innerText("#support"),/240 pairs/);
  assert.match(await plain.innerText("#support"),/3,618/);
  assert.match(await plain.innerText("#support"),/map/);
  assert.equal(await plain.locator("#planned li").count(),3);
  assert(await plain.locator("nav a[aria-current=page]").isVisible());
  for(const id of ["support","next","planned","research","cycle"]) {
    assert(await plain.locator("#"+id).isVisible());
    assert(await plain.locator(".overview a[href='#"+id+"']").isVisible());
  }
  assert(await plain.evaluate(()=>document.documentElement.scrollWidth<=innerWidth),"Roadmap width "+width);
  if(!offline)await plain.screenshot({path:out+"/roadmap"+width+".png",fullPage:true});
  await plain.close();
  console.log(offline?"offline":"web",width,"source, typed calls, all examples, contract, deadline and editor links");
}
async function main(){
  fs.mkdirSync(out,{recursive:true});
  await new Promise(resolve=>server.listen(0,"127.0.0.1",resolve));
  const browser=await chromium.launch({channel:process.env.CHROME_CHANNEL||undefined,headless:true});
  try{
    const url=process.argv[2]||"http://127.0.0.1:"+server.address().port+"/";
    for (const width of [1440,960,820,390,320]) await check(browser,url,width,false);
    await check(browser,pathToFileURL(path.resolve("dist/offline")).href+"/",1180,true);
  }finally{await browser.close();}
}
main().catch(e=>{console.error(e);process.exitCode=1;}).finally(()=>server.close());
