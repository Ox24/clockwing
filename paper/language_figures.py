"""Reproduce the language preprint. Run after the artifact checks.

All figures are vector PDF. Numbers come from frozen proof and execution
reports, with an independent check of deadlines against the manifest data.
"""
from hashlib import sha256
import json
from pathlib import Path
import figures as f

ROOT = Path(__file__).resolve().parents[1]
load = lambda name: json.loads((f.DATA/(name+".json")).read_bytes())
sha = lambda path: sha256(path.read_bytes()).hexdigest()
ink, muted, green, rust, pale = f.ink, f.muted, f.green, f.rust, f.pale


def records():
    a,b,c,d,e = map(load,["origins","blocks","deadlines","system-review","strict-review"])
    checks={"rank":load("rank-validation")}
    for prefix in ("","blocks-","timed-","route-"):
        checks.update(load(prefix+"validation")["controllers"])
    assert len(a)==14 and len(checks)==14
    rows=[]
    for src,r in a.items():
        name=Path(src).stem
        val=checks[name]
        assert sha(ROOT/src)==r["sha256"]["source"]
        assert sha(ROOT/r["host"])==r["sha256"]["profile"]
        assert val["wasm_sha256"]==r["sha256"]["binary"]
        assert set(val["counterexample_queries"].values())=={"unsat"}
        assert val["accepting_initial_scan"]=="sat"
        x,y,z=[r["opcodes"][k] for k in ("begin","finish","joint")]
        assert x+y==z
        rows.append(f"{name.capitalize()} & {val['slots']} & {r['sizes']['binary']:,} & {x} & {y} & {z} & {z+2304:,} "+r"\\")
    (f.HERE/"language_counts.tex").write_bytes(("\n".join(rows)+"\n").encode())
    assert sum(r["jobs"] for r in b.values())==100504
    assert b["pair"]["maximum_us"]==3151 and b["pair"]["attaining"]==11
    for name,file in (("control",d),("strict",e)):
        record=c[name]
        assert record["manifest"]==file["manifest_sha256"]==sha(ROOT/"systems"/(name+".cws"))
        for i,job in enumerate(file["tasks"]):
            assert job["sha256"]["source"]==sha(ROOT/"systems"/job["source"])
            assert job["sha256"]["profile"]==sha(ROOT/"systems"/job["profile"])
            label=record["summary"][i] if "summary" in record else record
            assert job["sha256"]["binary"]==label["guest"]
            price=record["fields"]
            s=price["supply"]-price["loss"]
            demand=price["entry"]+price["exit"]+price["opcode"]*(2304+job["opcodes"]["joint"])
            answer=10000+demand+((demand+s-1)//s)*price["loss"]
            if name=="control":
                assert label["latest"]==answer<=label["deadline"]
            else:
                assert answer==58000
    assert c["late"]["manifest"]==sha(ROOT/"systems/late.cws")
    assert c["late"]["guest"]==c["strict"]["guest"]
    assert c["control"]["minimumGap"]==7076
    assert sum(j["total"] for j in c["control"]["summary"])==105000
    assert [(r["first"]["response"],r["late"]) for name in ("strict","late")
        for r in c[name]["reports"]]==[(57996,0),(58000,0),(57997,0),(58001,2000)]
    return c


def arrow(a,b,x,y,color=muted):
    f.line(a,b,x,y,color,0.85)
    if a==x:
        d=1 if y<b else -1
        f.line(x-2,y+3*d,x,y,color,.85)
        f.line(x+2,y+3*d,x,y,color,.85)
    else:
        d=1 if x<a else -1
        f.line(x+3*d,y-2,x,y,color,.85)
        f.line(x+3*d,y+2,x,y,color,.85)


def paths():
    f.setup("language-paths",152,510)
    f.text(1,140,"BUILD",bold=True,color=muted)
    f.text(1,80,"REVIEW",bold=True,color=muted)
    f.text(1,20,"ASSUME",bold=True,color=rust)
    for x,title,sub in [(44,"Program + profile","task.cw and target.host"),(180,"Rust front end","bounded register plan"),
                         (316,"Direct encoder","closed integer subset"),(437,"Guest","task.wasm")]:
        w=62 if x==437 else (101 if x==316 else 112)
        f.box(x,114,w,34,pale)
        f.text(x+w/2,135,title,"mid",green,True,9)
        f.text(x+w/2,122,sub,"mid",ink,False,8)
        if x<437:
            arrow(x+w+1,131,x+w+18,131)
    f.line(100,114,100,98,green,1)
    f.line(468,114,468,98,green,1)
    for x,title,sub,w in [(44,"Lean reader","parse and expand",112),(180,"Semantics","contracts and ownership",112),
                           (316,"Byte interpretation","decode and count",100),(437,"Guest","same bytes",62)]:
        f.box(x,56,w,39,"#F4F6F5")
        f.line(x,95,x+w,95,green,1.3)
        f.text(x+w/2,79,title,"mid",ink,True,9)
        f.text(x+w/2,65,sub,"mid",muted,False,8)
    arrow(158,76,177,76)
    arrow(434,76,418,76)
    arrow(314,76,294,76)
    f.line(236,56,236,48,green,.95)
    f.line(236,48,365,48,green,.95)
    arrow(365,48,365,36,green)
    f.box(44,4,212,29,"#FAEEE8")
    f.text(150,21,"Processor and host contract","mid",rust,True,9)
    f.text(150,9,"Wake bound, CPU prices and service in every window","mid",ink,False,8)
    arrow(258,18,279,18,rust)
    f.box(282,4,217,29,ink)
    f.text(390,21,"Conditional deployment theorem","mid","#FFFFFF",True,9)
    f.text(390,9,"All modeled handoffs on time, disjoint reservations","mid","#D8F4EA",False,8)
    f.c.save()


def trace():
    f.setup("language-state",152)
    f.text(1,142,"MERGE",color=green,bold=True)
    f.text(249,142,"Two persistent requests","end",muted)
    width=25
    def cell(i):
        return 88+i*width
    for i in range(7):
        f.text(cell(i),127,str(i+3),"mid",muted)
    f.text(1,127,"Release",bold=True)
    events=[line.split() for line in load("language")["programs"]["merge"]["trace"][1:]]
    current=events[2:9]
    prior=events[1:8]
    rows=[("On time",[int(row[1]=="Ok") for row in current])]
    for k,name in [(5,"Previous west"),(6,"Previous east"),(4,"West first")]:
        rows.append((name,[int(row[k]) for row in prior]))
    for k,name in [(2,"Grant west"),(3,"Grant east")]:
        rows.append((name,[int(row[k]) for row in current]))
    for k,(key,values) in enumerate(rows):
        y=110-15*k
        f.line(1,y+10,250,y+10)
        f.text(1,y,key,bold=k>=4)
        for i,v in enumerate(values):
            color=rust if i==4 else green if k>=4 else ink
            if (v and k>=4) or i==4:
                f.box(cell(i)-10,y-3,20,12,"#FAE6DC" if i==4 else pale)
            f.text(cell(i),y,v,"mid",color if v or i==4 else muted,bool(v))
    f.line(1,30,250,30)
    f.text(1,16,"Release 7 is late and clears both request histories.",color=rust,bold=True)
    f.text(1,4,"The next grant requires two new accepted requests.",color=ink)
    f.c.save()


def slots(c):
    f.setup("language-slots",133)
    x=lambda t: 55+191*t/120000
    for v in range(0,121,20):
        u=x(v*1000)
        f.line(u,29,u,117)
        f.text(u,18,str(v),"mid",muted)
    for i,task in enumerate(c["control"]["summary"]):
        start=i*40000
        y=101-i*31
        f.text(1,y,task["name"],bold=True)
        a,b,d=x(start),x(start+10000),x(start+task["latest"])
        f.box(a,y-2,b-a,9,f.mint)
        f.box(b,y-2,d-b,9,green)
        f.line(d,y-3,d,y+8,ink,1)
        f.text(d,y+11,f"{(start+task['latest'])/1000:.3f}","end",green,True,8)
    f.text(150,5,"Time from the first release (µs)","mid",muted)
    f.box(2,17,7,7,f.mint)
    f.text(13,17,"Wake",color=ink)
    f.box(2,4,7,7,green)
    f.text(13,4,"Work",color=ink)
    f.c.save()


def edge(c):
    f.setup("language-edge",144)
    x=lambda n:91+20*(n-57995)
    for n in range(57995,58003):
        u=x(n)
        f.line(u,24,u,121,ink if n==58000 else f.grid,1.2 if n==58000 else .5)
        if n%2==0:
            f.text(u,13,f"{n:,}","mid",green if n==58000 else muted,n==58000)
    f.text(x(58000),130,"Deadline","mid",ink,True,8)
    f.text(0,130,"Exit cost (ns)",bold=True)
    for k,name in enumerate(["strict","late"]):
        for i,r in enumerate(c[name]["reports"]):
            ns=r["first"]["response"]
            y=108-21*i-53*k
            color=rust if ns>58000 else green
            f.text(0,y-3,f"{c[name]['fields']['exit']:,}",bold=True)
            f.text(30,y-3,["Normal","Fallback"][i])
            f.line(x(57995),y,x(ns),y,color,1.7)
            f.dot(x(ns),y,color)
            f.text(x(ns)-4,y+4,f"{ns:,}","mid",color,True)
    f.text(161,0,"Handoff time (ns)","mid",muted)
    f.c.save()


if __name__=="__main__":
    data=records()
    paths()
    trace()
    slots(data)
    edge(data)
    print("14 guests, 100,504 block cases and 125,000 service replays checked")
