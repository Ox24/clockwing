"""Generate the certificate note's figures and results table.

All numbers come from the recorded checks. A build also permits
verification against the actual binaries using research/paths.py.
"""
from collections import Counter
import json
import figures as f


def checked_data():
    source = json.loads((f.DATA / "paths.json").read_bytes())
    tasks = source["tasks"]
    references = {}
    for family in ("", "route-", "timed-"):
        references.update(json.loads((f.DATA / (family+"validation.json")).read_bytes())["controllers"])
    assert set(tasks) == set(references) and len(tasks) == 10
    assert source["guest_scans"] == 480
    for name, row in tasks.items():
        assert row["sha256"] == references[name]["wasm_sha256"]
        first, second = row["structural"]
        live = row["cases"]["pass"]
        stale = row["cases"]["stale"]
        m = row["targets"]
        t = name in ("settle", "warm")
        assert live[0] == stale[0] == row["begin"] == first-4
        assert second == 46 + 8*t + 4*m
        assert live[1] == 43 + 8*t + 4*m
        assert stale[1] == 46 + 8*t + 3*m
        assert row["cases"]["invalid"][1] == 17 + 3*m
        assert row["finish"] == max(live[1], stale[1])
        assert row["paired"] == row["begin"] + row["finish"]
        assert row["paired"] == max(map(sum, row["cases"].values()))
        assert row["saving"] == first+second-row["paired"] == 4+min(m, 3)
        assert row["full"] == 2304 + row["paired"]
        io = row["declared"]
        assert io["peak"] == row["paired"] + 12*io["puts"] + 6*io["gets"]
    assert Counter(tuple(r["reaches"]) for r in tasks.values()) == {
        ("pass",): 2, ("stale",): 7, ("pass", "stale"): 1}
    assert [k for k, r in tasks.items() if "outside_range" in r] == ["level"]
    assert tasks["level"]["outside_range"]["value"] == 2000
    return tasks


def table(tasks):
    rows = []
    for name in sorted(tasks, key=lambda k: (tasks[k]["targets"], k)):
        r = tasks[name]
        entries = [name.title(), r["targets"], sum(r["structural"]), r["begin"],
                   r["cases"]["pass"][1], r["cases"]["stale"][1],
                   r["paired"], r["declared"]["peak"], r["full"]]
        rows.append(" & ".join(map(str, entries)) + r" \\")
    (f.HERE/"path_counts.tex").write_bytes(("\n".join(rows)+"\n").encode())


def paths(tasks):
    f.setup("paired", 154)
    level = tasks["level"]
    left, top = 60, 127
    scale = 158/sum(level["structural"])
    f.text(0, 144, "Level", bold=True)
    f.text(left, 144, "Preparation", bold=True, color=f.green)
    f.text(left+67, 144, "Publication", bold=True, color=f.rust)
    f.text(250, 144, "Total", "end", bold=True)
    for i, (name, counts) in enumerate([
        ("Structural", level["structural"]), ("Stale", level["cases"]["stale"]),
        ("Accepted", level["cases"]["pass"]), ("Late", level["cases"]["late"]),
        ("Sequence", level["cases"]["sequence"]), ("Invalid", level["cases"]["invalid"])]):
        a,b = counts
        y = top - i*19
        x = left + a*scale
        f.text(0,y-3,name,bold=(i==1))
        f.box(left,y-6,158,12,f.pale)
        f.box(left,y-6,a*scale,12,f.green)
        f.box(x,y-6,b*scale,12,f.rust)
        f.text(left+a*scale/2,y-2.8,a,"mid","#ffffff",True)
        f.text(x+b*scale/2,y-2.8,b,"mid","#ffffff",True)
        f.text(250,y-3,a+b,"end",bold=True)
    f.line(0,17,252,17)
    f.text(0,4,"Counted WebAssembly instructions, excluding byte transfers",color=f.muted)
    f.c.save()


def price(tasks):
    f.setup("quote", 145)
    row = tasks["diverter"]
    x = lambda n: 28 + n*1.67
    y = lambda n: 25 + n*.81
    for j in [0,20,40,60,80,100,120]:
        f.line(x(0), y(j), x(128), y(j))
        f.text(x(0)-5,y(j)-2,j,"end",f.muted)
    for k in [0,16,32,48,64,80,96,112,128]:
        f.text(x(k),13,k,"mid",f.muted)
    f.text(28,135,"Maximum whole ns per opcode",bold=True)
    f.text(135,1,"Number of output bytes read","mid",bold=True)
    def limit(p,g):
        return min(36000//(row["begin"]+12*p),6700//(row["finish"]+6*g))
    for p, col, dash in [(3,f.green,None),(128,f.rust,[3,1])]:
        for g in range(128):
            now,nxt=limit(p,g),limit(p,g+1)
            if p==128 and now == limit(3,g):
                continue
            f.line(x(g),y(now),x(g+1),y(now),col,1.35,dash)
            f.line(x(g+1),y(now),x(g+1),y(nxt),col,1.35)
    assert (limit(3,2),limit(3,3),limit(128,2),limit(128,128)) == (100,91,21,8)
    f.dot(x(2),y(100),f.green)
    f.line(x(2)+2,y(100),x(11),y(100)+5,f.green)
    f.text(x(12),y(100)+3,"3 in, 2 out. Limit 100",color=f.green,bold=True)
    f.text(x(40),y(50),"3 input writes",color=f.green,bold=True)
    f.line(x(39),y(51),x(19),y(limit(3,19))+1,f.green)
    f.text(x(52),y(30),"128 input writes",color=f.rust,bold=True)
    f.line(x(51),y(31),x(35),y(21)+1,f.rust)
    f.dot(x(128),y(8),f.green)
    f.text(x(128),y(16),"8","end",f.green,True)
    f.c.save()


if __name__ == "__main__":
    data=checked_data()
    table(data)
    paths(data)
    price(data)
