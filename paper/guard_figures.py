"""Reproduce the two plots and numerical table in the output guard note."""
import csv
import json
from collections import defaultdict
import figures as f


def checked_data():
    raw = defaultdict(list)
    with (f.DATA/"guard-intervals.csv").open() as fh:
        for record in csv.DictReader(fh):
            task = record.pop("task")
            raw[task].append({k:int(n) for k,n in record.items()})
    guards = json.loads((f.DATA/"guards.json").read_bytes())
    summary = json.loads((f.DATA/"guard-intervals.json").read_bytes())
    simulation = json.loads((f.DATA/"guard-sim.json").read_bytes())
    assert set(raw)==set(guards)==set(summary)==set(simulation) and len(guards)==8
    for name,rows in raw.items():
        stats,gate = summary[name],guards[name]
        p,cut,due = (gate[k] for k in ("period","cutoff","publish"))
        age = gate["max_age_at_release"]
        assert cut==len(rows)==stats["offers"]
        assert (p,cut,due)==tuple(stats[k] for k in ("period_us","cutoff_us","due_us"))
        assert stats["min_gap_us"]==p+due-cut and stats["max_gap_us"]==p+due-1
        assert stats["max_snapshot_age_us"]==age+p+due-1
        assert gate["transition_mismatch"]=="unsat" and gate["register_bits"]==2151
        assert list(gate["property_counterexamples"].values())==["unsat"]*9
        assert list(gate["witnesses"].values())==["sat"]*5
        for t,r in enumerate(rows,1):
            assert (r["period_us"],r["cutoff_us"],r["due_us"])==(p,cut,due)
            assert r["offer_us"]==t and r["published_us"]==due
            assert r["gap_us"]==p+due-t and r["fallback_us"]==p+due
            assert r["held_ticks"]==p and r["release_age_us"]==age
            assert r["snapshot_age_at_last_held_tick_us"]==age+p+due-1
    assert sum(map(len,raw.values()))==362
    assert sum(s["edges"] for s in simulation.values())==154272
    assert sum(s["publications"] for s in simulation.values())==208
    print("All 362 rows, 8 guard and simulation summaries agree")
    return raw,simulation


def windows(raw):
    row=raw["diverter"][-1]
    a,d,p = (row[k] for k in ("offer_us","due_us","period_us"))
    assert (a,d,p)==(64,74,1000)
    f.setup("guard-window",142)
    x=lambda t: 41+t*2.52
    f.text(0,132,"Final accepted result",bold=True,size=9)
    f.text(250,132,"Job 1",align="end",color=f.muted)
    for y,name in [(99,"Submit"),(81,"Visible"),(36,"Submit"),(18,"Visible")]:
        f.text(0,y-3,name,color=f.muted)
        f.line(41,y,249,y)
    for start in [0,63]:
        for t in (0,a,d):
            f.line(x(t),start+10,x(t),start+47,f.grid,.7,[2,2])
    f.line(x(a),99,x(d),99,f.green,3)
    f.dot(x(a),99,f.ink)
    f.line(x(d),99,x(d),81,f.ink,1)
    f.line(x(0),81,x(d),81,f.muted,2)
    f.line(x(d),81,x(82),81,f.green,3)
    f.dot(x(d),81,f.green)
    f.text(x(0),112,"0 release",color=f.muted)
    f.text(x(a)+1,112,"64 offer","end",f.ink,True)
    f.text(x(d),112,"74","mid",f.green,True)
    f.text(x(28),86,"inhibited","mid",f.muted)
    f.text(x(d)-4,86,"open","end",f.green,True)
    f.text(0,62,"Next valid release",bold=True,size=9)
    f.text(250,62,"Job 2",align="end",color=f.muted)
    f.text(x(0),48,"1,000 release",color=f.muted)
    f.text(x(a)+2,48,"1,064 cutoff","end",f.muted)
    f.text(x(d)+4,48,"1,074","mid",f.rust,True)
    f.line(x(0),18,x(d),18,f.green,3)
    f.line(x(d),18,x(82),18,f.rust,3)
    f.dot(x(d),18,f.rust)
    f.text(x(30),39,"no offer","mid",f.muted,True)
    f.text(x(28),23,"open","mid",f.green,True)
    f.text(x(d)-4,23,"inhibit","end",f.rust,True)
    f.text(143,1,"Time since release of job 1 (µs)","mid",f.muted)
    f.c.save()


def intervals(raw,simulation):
    lines=[]
    order=sorted(raw,key=lambda t:(raw[t][0]["period_us"],raw[t][0]["cutoff_us"]))
    f.setup("guard-gaps",156)
    x=lambda v: 50 + v*2.46
    for v in range(0,81,10):
        f.line(x(v),23,x(v),144)
        f.text(x(v),13,v,"mid",f.muted)
    f.text(150,1,"Delay beyond one period (µs)","mid",f.muted)
    for i,name in enumerate(order):
        y=137-i*15.3
        entries=raw[name]
        first,last=entries[0],entries[-1]
        p=first["period_us"]
        low=last["gap_us"]-p
        high=first["gap_us"]-p
        active=name=="diverter"
        color=f.green if active else f.ink
        f.text(0,y-2.7,name.title(),color=color,bold=active)
        f.line(x(low),y,x(high),y,color,1.3)
        f.dot(x(low),y,color)
        f.dot(x(high),y,color)
        f.text(x(high)+6,y-2.6,high,color=color,bold=active)
        lines.append(f'{name.title()} & {p:,} & {len(entries)} & {first["due_us"]} & '
                     f'{p+low:,}--{p+high:,} & {first["snapshot_age_at_last_held_tick_us"]:,} & '
                     f'{simulation[name]["edges"]:,} '+r"\\")
    f.c.save()
    (f.FIG/"guard-summary.tex").write_bytes(("\n".join(lines)+"\n").encode())


if __name__=="__main__":
    data,sim=checked_data()
    windows(data)
    intervals(data,sim)
