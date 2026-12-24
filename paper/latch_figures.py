"""Regenerate the latch paper's figures and comparison table.

The admission chart comes from the independent corner enumeration.
Validate the 12-write example from the sensor word and every recorded
mask histogram before drawing the two-loss trace.
"""
from collections import Counter
import json
import figures as f


def data():
    report = json.loads((f.DATA/"latches.json").read_bytes())
    signals = list(map(int, "0"+report["register"]["motif"]))
    command = [0]+[x*y for x,y in zip(signals, signals[1:])]
    assert "".join(map(str, command)) == report["rank"]["commands"]
    rank = [command[:k].count(x) for k,x in enumerate(command)]
    assert rank == report["rank"]["tags"] and len(command) == 13
    for policy,counts in report["rank"]["groups"].items():
        if policy == "commands":
            labels = [0]*13
        elif policy == "parity":
            labels = [k % 2 for k in range(13)]
        else:
            name,_,q = policy.split("_")
            labels = [k % int(q) for k in (rank if name == "rank" else range(13))]
        sent = tuple(zip(command, labels))
        seen = Counter()
        for mask in range(4096):
            received = [sent[0]]
            for i, current in enumerate(sent[1:]):
                received.append(received[-1] if (1<<i) & mask else current)
            seen[tuple(received)] += 1
        hist = {int(k):v for k,v in counts["histogram"].items()}
        assert len(seen) == counts["observations"] and seen[sent] == counts["perfect"]
        assert Counter(seen.values()) == hist
    assert sum(r["paths"] for r in report["finite"]) == 2450960
    assert sum(r["candidates"] for r in report["finite"]) == 30721
    arm = json.loads((f.DATA/"arm.json").read_bytes())["programs"]
    traces = [t for d in arm.values() for t in d["runs"].values()]
    assert len(traces) == 6 and sum(len(r["rows"]) for r in traces) == 52
    assert max(r["batch_peak_bytes"] for r in traces) == 3100
    assert max(r["scan_peak_bytes"] for r in traces) == 2372
    path = json.loads((f.DATA/"rank-paths.json").read_bytes())["tasks"]["rank"]
    bits = json.loads((f.DATA/"rank-validation.json").read_bytes())
    assert path["sha256"] == bits["wasm_sha256"] and bits["slots"] == 66
    assert path["declared"]["peak"] == 531 and path["paired"] == 465
    return report, command, rank


def window():
    # Zoom the critical end of the schedule. Tick positions are microseconds.
    f.setup("aperture", 135)
    x = lambda t: 60+(t-336)*5.3
    for k in range(340, 371, 5):
        a = x(k)
        f.line(a,19,a,108)
        f.text(a,7,k,"mid",f.muted)
    f.text(2,121,"Device time from cycle origin (microseconds)",bold=True)
    for y,name in [(98,"Arrival"),(78,"Setup"),(58,"Latch"),(38,"Targets")]:
        f.text(2,y-2,name)
    f.line(65,98,x(340),98,f.green,3)
    f.dot(x(340),98,f.green)
    f.text(x(340)+6,95,"Latest write at 340",color=f.green,bold=True)
    f.box(x(340),74,x(352)-x(340),8,f.ink)
    f.text(x(352)+5,75,"Ready by 352",bold=True)
    f.box(x(355),54,x(365)-x(355),8,f.mint)
    f.line(x(360),51,x(360),65,f.green,2)
    f.text(x(355)-5,55,"360 ± 5","end",f.green,True)
    f.line(x(365),19,x(365),70,f.rust,1.3,[2,1])
    f.text(x(365)-3,19,"Age limit at 365","end",f.rust,True)
    for k in range(357,361):
        f.dot(x(k),38,f.green)
    f.text(x(357)-5,35,"357 to 360","end",f.green,True)
    f.c.save()


def calendar(report):
    rows = report["phases"]["histogram"]
    f.setup("calendar", 136)
    x = lambda k: 22+10.7*k
    y = lambda n: 24+1.25*n
    f.text(2,124,"Feasible transport limits (of 99)",bold=True)
    for n in range(0,61,20):
        f.line(x(0),y(n),x(20),y(n))
        f.text(x(0)-7,y(n)-3,n,"end",f.muted)
    for k in range(0,21,5):
        f.text(x(k),13,k,"mid",f.muted)
    f.text(129,2,"Latch uncertainty (microseconds)","mid")
    for row in rows:
        k = row["uncertainty"]
        assert row["feasible"] == 68-2*k
        assert row["fixed"] == (63-k if k <= 5 else 0)
        assert row["points"] == (68-2*k)*(69-2*k)//2
    for key,color in [("feasible",f.green),("fixed",f.rust)]:
        for i,row in enumerate(rows):
            if i:
                f.line(x(i-1),y(rows[i-1][key]),x(i),y(row[key]),color,1.15)
            f.dot(x(i),y(row[key]),color)
    f.text(121,101,"Movable target",color=f.green,bold=True)
    f.text(102,43,"Fixed at 360",color=f.rust,bold=True)
    f.line(96,44,86,26,f.rust,0.7)
    f.text(89,66,"6 exceeds the age limit",color=f.rust,bold=True)
    f.line(87,68,82,68,f.rust,1.2)
    f.c.save()


def register(command, rank):
    f.setup("tag-history",143)
    x = lambda k: 76+13.8*k
    f.box(x(0)-6,6,12,135,f.pale)
    f.box(x(3)-6,6,25.8,135,"#FCEDE4")
    f.text(x(3.5),134,"Lost","mid",f.rust,True,7.5)
    f.text(2,120,"Slot",bold=True)
    for i in range(13):
        f.text(x(i),120,i,"mid",f.ink,True)
    f.line(0,115,251,115)
    for y, title, labels in [(99,"Command",command),(60,"Slot bit",[i%2 for i in range(13)]),
                              (21,"Use count",rank)]:
        f.text(2,y+2,title,bold=True)
        f.text(2,y-11,"Observed",color=f.muted)
        for k,t in enumerate(labels):
            v = labels[2] if k in (3,4) else t
            f.text(x(k),y+2,t,"mid")
            if v != t:
                f.box(x(k)-5,y-14,10,11,f.rust)
                f.text(x(k),y-11,v,"mid","#FFFFFF",True)
            else:
                f.text(x(k),y-11,v,"mid",f.muted)
        if y > 21:
            f.line(0,y-19,251,y-19)
    f.c.save()


def table(report):
    summary = report["inputs"]["encodings"]
    assert report["inputs"]["signal_mask_pairs"] == 4096**2
    rows = []
    for q in (1,2,4,7,8):
        variants = [("None","command")] if q == 1 else [
            ("Slot", "parity" if q == 2 else "slot"+str(q)),("Per command","rank"+str(q))]
        for name, key in variants:
            row = summary[key]
            if name == "Per command":
                assert row["histories"] >= prev["histories"] and row["complete"] >= prev["complete"]
            rows.append(" & ".join([str(q),name]+[f"{row[k]:,}" for k in ("minimum","histories","complete")])
                        + r" \\")
            prev = row
        if q != 8:
            rows.append(r"\addlinespace[2pt]")
    (f.HERE/"latch_counts.tex").write_bytes(("\n".join(rows)+"\n").encode())


if __name__ == "__main__":
    report,command,rank = data()
    window()
    calendar(report)
    register(command,rank)
    table(report)
