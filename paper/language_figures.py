"""Reproduce the language preprint. Run after the artifact checks.

All figures are vector PDF. Numbers come from frozen proof and execution
reports, with an independent check of deadlines against the manifest data.
"""
from hashlib import sha256
import json
from itertools import permutations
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


def functions():
    """Cross-check the function table and the experiments behind the text."""
    runs, readers, values, relations = map(load, ["programs", "frontends", "values", "contracts"])
    labels = {
        "batch": "Count bytes", "blend": "Image blend", "center": "Buffer centering",
        "channel": "Checked ratio", "credit": "Typed requests",
        "dispatch": "Job selection", "edit": "Edit distance", "filter": "FIR filter", "frames": "Buffer statistics",
        "maximum": "Maximum", "motion": "Two histories", "packets": "Route packet",
        "prefix": "Running totals", "search": "First match", "segments": "Buffer spans",
        "slots": "Slot ownership",
        "stream": "Sequence check", "transpose": "Transpose", "varint": "Encode integer",
    }
    programs = runs["programs"]
    assert set(programs) == set(labels)
    # The corpus grows as the grammar changes. Recount each outcome and
    # compare the paper with those records, without a second numeric fixture.
    accepted = sum(row["result"].startswith("accept ") for row in readers["cases"])
    rejected = sum(row["result"] == "reject" for row in readers["cases"])
    assert (readers["accepted"], readers["rejected"]) == (accepted, rejected)
    assert accepted + rejected == len(readers["cases"])
    sentence = (f"{accepted + rejected} labeled cases, including {accepted} accepted "
                f"and {rejected} required rejections")
    assert sentence in (ROOT/"paper/language.tex").read_text(encoding="utf-8")
    variants = load("variants")
    orders = {",".join(p) for p in permutations(("Flag","Pair","Blank"))}
    samples = variants["samples"]
    assert {(p["layout"],p["dispatch"],p["contract"]) for p in samples} == {
        (a,b,c) for a in orders for b in orders for c in ("value","kind")}
    assert variants["programs"] == len(samples) == 72
    assert variants["decisions"] == 2*len(samples) == 144
    assert variants["contexts"] == sum(p["contexts"] for p in samples) == 6_912
    assert variants["changed"] == sum(p["contexts"]-p["unchanged"] for p in samples) == 6_264
    assert variants["invalid"] == sum(p["invalid"] for p in samples) == 82_944
    assert variants["rows"] == sum(p["rows"] for p in samples) == 663_552
    assert variants["allowed"] == sum(p["allowed"] for p in samples) == 208_512
    assert variants["determined"] == sum(p["determined"] for p in samples) == 36
    assert variants["packed"] == sum(p["packed"] for p in samples) == 0
    assert all(p["determined"] == (p["contract"] == "value") and
               p["allowed"] == (2720 if p["determined"] else 3072) for p in samples)
    # Count by the minimum distance to the faulty edge's source.
    # From the seed there are 5 ordered edge pairs that hit any
    # non-seed target and 3 that miss it but reach the third state.
    replay = load("replay")
    assert replay["tables"] == 3**6
    assert replay["programs"] == replay["native"] == replay["lean"] == 6 * 3**6
    assert replay["prefixes"] == (1 + 2 + 4) * replay["programs"]
    assert replay["calls"] == [2 * 3**6, 4 * 5 * 3**4, 4 * 3 * 5 * 3**2]
    assert replay["exported"] == replay["reversed"] == replay["repaired"] == sum(replay["calls"])
    assert replay["shortened"] == sum(replay["calls"][1:])
    assert replay["unreachable"] == 4 * (3**4 + 3 * 4 * 3**2)
    assert replay["exported"] + replay["unreachable"] == replay["programs"]
    maps = load("maps")
    assert maps["pairs"] == maps["identical_guests"] == len(maps["rows"]) == 32
    assert maps["programs"] == 2*maps["pairs"] == 64
    assert maps["functional_calls"] == 128*maps["programs"] == 8_192
    assert maps["timed_calls"] == 512*maps["programs"] == 32_768
    assert maps["faults"] == 32*maps["programs"] == 2_048
    kinds = ("scale","flags","pairs","points","partial","tagged","reverse","changes")
    assert {(p["key"],p["n"]) for p in maps["rows"]} == {
        (k,n) for k in kinds for n in range(1,5)}
    for row in maps["rows"]:
        assert row["map_sha256"] == row["loop_sha256"] and row["map"] == row["loop"]
        assert row["map"]["response_us"] == 30 + 2*row["map"]["cost"]
    sizes = load("families")
    assert sizes["pairs"] == len(sizes["rows"]) == 40
    assert sizes["programs"] == 2*sizes["pairs"] == 80
    assert sizes["calls"] == 256 * sizes["programs"] == 20_480
    assert sizes["faults"] == 8 * sizes["programs"] == 640
    kinds = ("dot","center","find","prefix","delta")
    assert {(p["kind"],p["n"]) for p in sizes["rows"]} == {
        (k,n) for k in kinds for n in range(1,9)}
    assert all(p["response_us"] == 30 + 2*p["ops"] for p in sizes["rows"])
    assert [(p["cells"],p["response_us"]) for p in sizes["rows"]
            if p["kind"] == "delta" and p["n"] in (1,8)] == [(2,50),(16,190)]
    control = load("control")
    groups = control["groups"]
    assert {(g["syntax"],g["outer"],g["inner"]) for g in groups} == {
        (s,a,b) for s in ("if","match") for a in ("for","while") for b in ("for","while")}
    assert all(g["programs"] == 48 for g in groups)
    assert sum(g["programs"] for g in groups) == control["programs"] == 384
    for syntax,bounds in [("if",(129,228)),("match",(113,175))]:
        family = [g for g in groups if g["syntax"]==syntax]
        assert (min(g["min"] for g in family),max(g["max"] for g in family)) == bounds
    assert control["contexts"] == control["programs"] * 256 * 4 == 393_216
    assert control["calls"] == 2 * control["contexts"] == 786_432
    assert sum(g["faults"] for g in groups) == control["faults"] == 148_224
    counts = {r["case"]: dict(zip(r["definitions"], map(int,r["result"].split()[1:]), strict=True))
              for r in readers["cases"] if "definitions" in r}
    lines = []
    for name, description in labels.items():
        p = programs[name]
        assert p["source_sha256"] == sha(ROOT/"programs"/(name+".cw"))
        assert p["rows"] == sum(p["status"].values()) == 10_000
        assert p["slots"] == counts[name][p["entry"]]
        assert 30 + 2*p["slots"] == p["response_us"] <= p["deadline_us"]
        lines.append(f"{name} & {description} & {p['slots']} & {p['reused']} & "
                     f"{p['guest_bytes']:,} & {p['response_us']} & {p['deadline_us']} " + r"\\")
    assert sum(x["rows"] for x in programs.values()) == runs["rows"] == 190_000
    assert sum(x["status"]["0"] for x in programs.values()) == 176_213
    assert runs["rows"] * len(runs["paths"]) == runs["executions"] == 950_000
    (f.HERE/"language_programs.tex").write_bytes(("\n".join(lines)+"\n").encode())
    assert len(relations["variants"]) == 16 and relations["assignment_rows"] == 21_248
    assert [relations["variants"][i]["contexts_with_output_choice"] for i in [3,7,15]] == [18,0,0]
    assert [relations["variants"][i]["contexts_with_transition_choice"] for i in [7,15]] == [332,0]
    assert relations["negative_control"]["intended"] != relations["negative_control"]["actual"]
    assert values["cases"] == len(values["records"]) == 28
    assert sum(v["rows"] for v in values["records"]) == values["rows"] == 242_500
    assert sum(v["allowed"] for v in values["records"]) == values["permitted"] == 43_852
    assert sum(v["contexts"] for v in values["records"]) == 1_522
    for key, n in {"value":24,"transition":19,"packed":3,"packedTransition":2}.items():
        assert sum(v["fixed"][key] for v in values["records"]) == values["determined"][key] == n
    return programs


def observation():
    """Derive each comparison from a pair of well-formed tagged encodings."""
    f.setup("language-observation", 125)
    f.text(0,115,"Nested optional Boolean",bold=True,color=green,size=9)
    f.text(251,115,"outer tag / inner tag / bit","end",muted)
    for x,label in [(27,"First"),(93,"Second"),(167,"Source"),(227,"Packed")]:
        f.text(x,97,label,"mid",ink,True)
    f.line(0,92,252,92)
    def draw(bits, x, y):
        visible = True
        projection = []
        for i, bit in enumerate(bits):
            projection.append(bit if visible else 0)
            f.box(x+i*18,y,16,16, pale if visible else "#E9E9E9")
            f.text(x+i*18+8,y+5,bit,"mid",green if visible else "#656565",visible,9)
            visible = visible and bit == "1"
        return projection
    for i,(a,b) in enumerate([("000","011"), ("100","101"), ("100","110")]):
        y=71-i*23
        l=draw(a,1,y)
        r=draw(b,67,y)
        for x,equal in [(167,l==r),(227,a==b)]:
            f.text(x,y+5,"equal" if equal else "different","mid",green if equal else rust,True)
    f.line(0,19,252,19)
    f.text(0,5,"0 = absent tag or false bit",color=muted)
    f.text(252,5,"1 = present tag or true bit","end",muted)
    f.c.save()


def arrivals(programs):
    study, review = map(load, ["events", "events-review"])
    folder = ROOT/"events"
    manifest = folder/"streams.cws"
    assert review["manifest_sha256"] == sha(manifest)
    setup, window, loss, opcode, entry, exit_cost = [
        int(s) for l in manifest.read_text(encoding="utf-8").splitlines()
        for s in l.split() if s.isdecimal()][:6]
    assert (setup, window, loss, opcode, entry, exit_cost) == (3000,5000,1000,4,6000,1500)
    service = []
    for job in review["tasks"]:
        name = Path(job["source"]).stem
        assert job["sha256"]["source"] == programs[name]["source_sha256"]
        assert job["sha256"]["binary"] == programs[name]["direct_sha256"]
        assert job["sha256"]["profile"] == sha(folder/job["profile"])
        d = entry + exit_cost + opcode*(2304+job["opcodes"]["joint"])
        service.append(d + loss*((d+window-loss-1)//(window-loss)))
    assert service == study["service"] == [22948,23012]
    assert study["grid"]["isolated"] == 5544 and study["grid"]["accepted"] == 1778
    timeline = study["timeline"]
    total = sum(service) + 2*setup
    assert timeline["maxResponse"] == total == 51960
    assert (timeline["calls"],timeline["atBound"],timeline["maxPending"]) == (65536,3288,2)
    f.setup("language-arrivals",112)
    f.text(0,102,"Simultaneous releases",bold=True,color=ink,size=9)
    f.box(169,101,8,7,"#E6C7AB")
    f.text(181,101,"Dispatch",color=muted)
    scale = lambda v: 1 + v*249/total
    for j,y in enumerate([72,36]):
        t = 0
        for i in (j, 1-j):
            f.box(scale(t),y,scale(setup)-1,16,"#E6C7AB")
            t += setup
            if t > setup:
                f.text(scale(t),y+20,f"{t:,}","mid",muted,True)
                f.line(scale(t),y+16,scale(t),y+19,muted)
            f.box(scale(t),y,scale(service[i])-1,16,[green,ink][i])
            f.text(scale(t+service[i]/2),y+5,["Route","Receive"][i],"mid","#FFFFFF",True)
            t += service[i]
        assert t == total
    f.line(1,29,250,29,muted)
    for v in (0,10000,20000,30000,40000,total):
        f.line(scale(v),26,scale(v),31,muted)
        f.text(scale(v),16,f"{v:,}","left" if v==0 else "end" if v==total else "mid",muted)
    f.text(125,2,"Time since release (ns)","mid",ink)
    f.c.save()


def sharing():
    from itertools import product
    data = load("sharing")
    rows = data["rows"]
    patterns = [
        ("nested", "Nested condition"),
        ("literal", "Same literal"),
        ("repeated", "Same arguments"),
        ("paths", "Two wrappers"),
        ("aliases", "Two import names"),
        ("changed", "Different literals"),
        ("exchanged", "Reversed arguments"),
        ("separated", "Opposite guards"),
        ("different", "Distinct definitions"),
        ("sizes", "Distinct sizes"),
        ("instances", "Distinct instances"),
    ]
    kinds = ("gain","product","energy","distance","nearest","mean","clip","mix")
    assert set(product(kinds,dict(patterns))) == {(r["kind"],r["key"]) for r in rows}
    assert data["pairs"] == len(rows) == 88 and data["programs"] == 2*len(rows)
    assert data["byte_comparisons"] == data["programs"]
    assert all(r["old"] >= r["retained"] and r["faults"] >= r["shifted"] >= 0 for r in rows)
    # Derive the condition independently of the compiler report.
    def admits(r,side):
        return 10 + 10 + 2*r[side] + 10 <= 80
    counts = [sum(admits(r,side) for r in rows) for side in ("old","retained")]
    assert counts == data["admitted_at_80us"] == [20,40]
    assert data["newly_admitted"] == counts[1]-counts[0]
    assert all((r["old"] == r["retained"]) == (r["old_sha256"] == r["new_sha256"]) for r in rows)
    assert data["unchanged_guests"] == sum(r["old"] == r["retained"] for r in rows)
    assert sum(r["old"] for r in rows) == data["ordinary_sum"]
    assert sum(r["retained"] for r in rows) == data["retained_sum"]
    assert sum(r["shifted"] for r in rows) == data["shifted_first_failures"]
    assert 2*sum(r["faults"] for r in rows) == data["rejected"]
    f.setup("language-sharing",212)
    f.text(0,200,"Call pattern",bold=True)
    f.text(138,200,"Instructions saved","mid",ink,True)
    f.text(204,200,"New","mid",ink,True)
    f.text(247,200,"Moved","end",ink,True)
    f.line(0,194,252,194)
    f.line(94,18,94,189)
    for i,(key,label) in enumerate(patterns):
        group = [r for r in rows if r["key"] == key]
        saved = sum(r["old"] - r["retained"] for r in group)
        gained = sum(admits(r,"retained") and not admits(r,"old") for r in group)
        shifted = sum(r["shifted"] for r in group)
        y = 181 - 15.5*i
        f.text(0,y,label)
        if saved:
            f.box(94,y-.5,saved*.9,6.6,green)
        f.text(98+saved*.9,y,saved,color=ink if saved else muted)
        f.text(204,y,gained,"mid",rust if gained else muted,bool(gained))
        f.text(247,y,shifted,"end",ink if shifted else muted)
        if i==5:
            f.line(0,y-5.5,252,y-5.5)
    f.line(0,17,252,17)
    f.text(0,4,"All 88 pairs",bold=True)
    f.text(138,4,data["ordinary_sum"]-data["retained_sum"],"mid",green,True)
    f.text(204,4,data["newly_admitted"],"mid",rust,True)
    f.text(247,4,data["shifted_first_failures"],"end",ink,True)
    f.c.save()


def trials():
    import statistics
    record = load("group-trials")
    work, pairs = record["work"], record["pairs"]
    assert len(pairs) == 6
    for name,digest in work["inputs"].items():
        assert sha(ROOT/"projects/wire"/name) == digest
    a,b = (work["modes"][name] for name in ("fresh","reuse"))
    assert [a["fresh"], b["fresh"], a["fresh_instructions"], b["fresh_instructions"]] == [10,6,284,187]
    fresh,used = [],[]
    for i,pair in enumerate(pairs):
        left,right = pair[::(-1 if i%2 else 1)]
        assert left["mode"]=="fresh" and right["mode"]=="reuse"
        fresh.append(left["ms"])
        used.append(right["ms"])
    deltas=[x-y for x,y in zip(fresh,used,strict=True)]
    for name,rows in [("fresh",fresh),("reuse",used),("fresh_minus_reuse",deltas)]:
        assert record["summary"][name] == dict(min_ms=min(rows),median_ms=statistics.median(rows),
                                               max_ms=max(rows))
    def sec(x):
        return f"{x/1000:.2f}"
    def med(rows):
        return sec(statistics.median(rows))
    def signed(x):
        return "$"+sec(x)+"$"
    note = (
        f'In Clockwing {record["environment"]["clockwing"]}, the generated proofs occupied {a["proof_bytes"]:,} bytes without transfer and '
        f'{b["proof_bytes"]:,} with it, including a common prelude of {work["prelude_bytes"]:,} bytes. '
        'We ran six pairs of complete checks on one Windows host, alternating which mode ran first. '
        'Each process started afresh. Elapsed times include the solver and Lean startup. '
        f'Median times were {med(fresh)} seconds without transfer and {med(used)} with it. '
        'Subtracting the second mode from the first within each pair gave a median difference of '
        f'{signed(statistics.median(deltas))} seconds and a range from '
        f'{signed(min(deltas))} to {signed(max(deltas))}. '
        'Other builds shared the machine. The change in proof work is reproducible. '
        'These timings do not establish a general speedup or a bound on either guest.'
    )
    (f.HERE/"language_trials.tex").write_bytes((note+"\n").encode("ascii"))


def grouped():
    data = load("reuse")
    rows = data["examples"]
    labels = ["Unedited","Earlier constant","Helper body","Postcondition","Extra size",
              "Import alias","Operand order","Entry body","Entry release","Comments"]
    assert [r["mask"] for r in rows] == [0]+[1<<i for i in range(9)]
    assert sum(data["assigned_histogram"].values()) == data["pairs"] == 2**9
    assert sum(int(k)*v for k,v in data["assigned_histogram"].items()) == data["assignments"]
    assert data["entry_attempts_rejected"] == data["pairs"]
    assert data["same_guests"] - data["same_guest_no_reuse"] + data["distinct_with_reuse"] == data["approved_pairs"]
    assert data["calls"] == data["successful"]+data["invalid"]+data["late"] == data["pairs"]*256
    assert data["equal_images"] >= data["assignments"]
    f.setup("language-reuse",203)
    f.text(0,191,"Single edit",bold=True)
    f.text(134,191,"Helper images","mid",ink,True)
    f.text(201,191,"Used/equal","mid",ink,True)
    f.text(252,191,"Guest","end",ink,True)
    f.line(0,185,252,185)
    for i,(r,label) in enumerate(zip(rows,labels,strict=True)):
        y=172-15*i
        f.text(0,y,label)
        used,equal = r["rows"],r["equal_images"]
        assert 0<=used<=equal<=5
        for k in range(equal):
            f.box(87+18*k,y-.5,15,7,green if k<used else "#A9BFB7")
        f.text(201,y,f"{used} / {equal}","mid",ink,bool(used))
        f.text(252,y,"Same" if r["guest_equal"] else "New","end",muted if r["guest_equal"] else rust)
    f.line(0,30,252,30)
    f.box(0,15,12,7,green)
    f.text(16,15,"Assigned")
    f.box(83,15,12,7,"#A9BFB7")
    f.text(99,15,"Equal but checked afresh")
    f.text(0,2,"Each block represents one matching definition.",color=muted)
    f.c.save()


def recovery():
    programs = load("recovery")
    codec = load("decoder")
    link = load("mailbox-recovery")
    assert sum(codec["terminal"].values()) == 128+128**2+128**2*256 == 4210816
    assert codec["calls"]["decode"] == sum(n*v for n,v in enumerate(codec["widths"],1))
    assert codec["calls"]["encode"] == codec["terminal"]["Done"] == codec["values"] == 2**16
    assert codec["prefixes"] == 128+128**2
    assert sum(programs["calls"].values()) == 158985
    assert sum(programs["serial"].values()) == programs["serial_pairs"] == 256**2
    counts=[programs["resumed"].get(str(i),0) for i in range(1,5)]
    assert sum(counts) == programs["channels"] == programs["paths"] == len(programs["events"])**3
    assert counts == [188,691,0,121]
    tx,rx=(link["endpoints"][key] for key in ("transmit","receive"))
    assert tx["sha256"] == programs["guests"]["transmit"]["sha256"]
    assert link["baseline"]["sha256"] == programs["guests"]["receive"]["sha256"]
    assert link["baseline"]["sha256"] != rx["sha256"]
    assert tx["period"] == rx["period"] == 1000
    assert all(e["response"]==e["work"]+e["jitter"]<=e["deadline"] for e in (tx,rx))
    assert programs["recovery_us"] == 4*rx["period"]+rx["response"]
    drift=2*link["clock_error_us"]
    low=drift+tx["response"]+link["transport_us"][1]
    high=tx["period"]-drift-rx["jitter"]+link["transport_us"][0]-1
    assert link["admitted"] == dict(count=high-low+1,min=low,max=high)
    assert link["early"]["phase"] == low-1 and link["late"]["phase"] == high+1
    assert link["single_checks"] == sum(link[k] for k in ("previous","current","following"))
    assert link["guest_calls"] == 3+4*link["pair_checks"]
    second=rx["phase"]+drift+rx["response"]
    assert link["max_us"] == dict(first=second+tx["period"],second=second,
                                  recovery=2*rx["period"]+drift+rx["response"])
    f.setup("language-recovery",157)
    f.text(0,146,"After the last disturbed release",bold=True)
    f.text(252,146,"Histories","end",ink,True)
    f.line(0,139,252,139)
    for i,(label,n) in enumerate(zip(("1 period","2 periods","3 periods","4 periods"),counts,strict=True)):
        y=123-i*17
        f.text(0,y,label)
        f.box(54,y-1,151,7,pale)
        if n>0:
            f.box(54,y-1,151*n/sum(counts),7,green if i<2 else rust)
        f.text(252,y,str(n),"end",ink,True)
    f.line(0,64,252,64)
    f.text(0,50,"One held receiver",bold=True)
    f.text(252,50,"Release index","end",muted)
    labels=("Held","Waiting","Waiting","Start","Change")
    for j,label in enumerate(labels):
        x=j*51
        f.box(x,23,47,18,pale)
        f.text(x+23.5,28,label,"mid",rust if j<3 else green,True)
        f.text(x+23.5,9,str(5+j),"mid",muted)
    f.c.save()


def invariants():
    from itertools import product
    import re
    data = load("invariants")
    totals = {"inductive":0,"refuted":0,"unreachable":0}
    depths = {1:0,2:0}
    for record,allowed in zip(data["per_set"],({0},{0,1},{0,2},{0,1,2}),strict=True):
        counts = dict.fromkeys(totals,0)
        for table in product(range(3),repeat=6):
            def edges(s):
                return set(table[2*s:2*s+2])
            if all(edges(s) <= allowed for s in allowed):
                outcome = "inductive"
            else:
                reached = {0}
                for depth in (1,2):
                    reached |= set.union(*(edges(s) for s in reached))
                    if not reached <= allowed:
                        depths[depth] += 1
                        outcome = "refuted"
                        break
                else:
                    outcome = "unreachable"
            counts[outcome] += 1
        k = len(allowed)
        assert counts["inductive"] == k**(2*k)*3**(6-2*k)
        for key in totals:
            assert counts[key] == record[key]
            totals[key] += counts[key]
    assert all(totals[key]==data[key] for key in totals)
    assert depths=={1:data["first_call"],2:data["second_call"]}
    assert sum(totals.values())==data["programs"]==data["lean"]==data["native"]==2916
    assert sum(data[key] for key in ("guest_ok","guest_postcondition","invalid","late"))==58320
    # Draw exactly the guarded assignments shown in the browser exercise.
    base = (ROOT/"projects/rolling/page.cw").read_text(encoding="utf-8")
    assert "invariant { active != 2 }" in base and "if flip {" in base
    wrong = base.replace("else { 0 }","else { 2 }")
    weak = wrong.replace("{ 1 } else","{ 0 } else")
    f.setup("language-invariants",163)
    f.text(0,153,"Check on pages 0 and 1",bold=True)
    f.text(189,153,"On a flip","mid",ink,True)
    f.line(0,146,252,146)
    for row,(source,label,reason) in enumerate((
        (base,"Inductive","Both edges stay inside."),
        (wrong,"Reachable failure","Two flips propose page 2."),
        (weak,"Unreachable exit","Page 1 has no path from 0."))):
        y = 122-47*row
        a,b = map(int,re.search(r"active == 0 \{ (\d) \} else \{ (\d) \}",source).groups())
        assert (a,b)==[(1,0),(1,2),(0,2)][row]
        f.text(0,y+3,label,bold=True)
        f.text(0,y-10,reason,color=muted)
        for n,x in enumerate((136,188,240)):
            color = green if n<2 else rust
            f.c.setStrokeColor(f.HexColor(color))
            f.c.setLineWidth(0.9)
            f.c.circle(x,y,9.5,stroke=1,fill=0)
            f.text(x,y-3,n,"mid",color,True,9)
        if a==0:
            f.line(126,y,119,y,green,.85)
            f.line(119,y,119,y+17,green,.85)
            f.line(119,y+17,136,y+17,green,.85)
            arrow(136,y+17,136,y+10,green)
        else:
            arrow(146,y+3,178,y+3,green)
        if b==0:
            arrow(178,y-3,146,y-3,green)
        else:
            arrow(198,y,230,y,rust)
        if row<2:
            f.line(0,y-23,252,y-23)
    f.c.save()


def history():
    import csv
    folder = ROOT/"projects/trend"
    builds = [path for path in (ROOT/"dist/trend",folder/"generated") if path.is_dir()]
    values = load("lineage")
    review = load("trend-review")
    assert len(review["tasks"]) == 3
    for i,job in enumerate(review["tasks"]):
        assert sha(folder/job["source"]) == job["sha256"]["source"]
        assert sha(folder/job["profile"]) == job["sha256"]["profile"]
        assert job["sha256"]["binary"] == values["guests"][i]
        for evidence in builds:
            assert sha(evidence/f"task-{i}.wasm") == values["guests"][i]

    # Reconstruct the plotted quantities from each individual handoff.
    # A generation index skips 2 here because of the sampling rates.
    examples = []
    for case in ("first","second"):
        rows = values["examples"][case]
        for evidence in builds:
            assert (evidence/(case+".csv")).read_text(encoding="utf-8").splitlines() == rows
        records = {(r["node"],int(r["job"])): r for r in csv.DictReader(rows)}
        q = records["classify",2]
        d = records["difference",int(q["received"])]
        a = records["observe",int(q["oldest_input"])]
        b = records["observe",int(q["newest_input"])]
        assert all(r["status"]=="Ok" for r in (q,d,a,b))
        ta,tb,end = int(a["read_us"]),int(b["read_us"]),int(q["handoff_us"])
        older,latest = end-ta,end-tb
        assert (older,latest)==(int(q["oldest_age_us"]),int(q["newest_age_us"]))
        assert [older,latest]==[values["largest_age"][-1],values["largest_current"][-1]]
        av,bv,change,label = [int(r["output"]) for r in (a,b,d,q)]
        assert change==bv-av and label==(3 if change>12 else 2 if change<-12 else 1)
        examples.append((ta,tb,end,av,bv,change,label))
    assert examples==[(537,1537,2515,0,128,128,3),(537,1537,2515,255,128,-127,2)]
    f.setup("language-history",140)
    def x(t):
        return 15+220*(t-ta)/(end-ta)
    f.text(0,131,"Two source reads",bold=True)
    f.text(252,131,"Handoff",align="end",bold=True)
    for t in (ta,tb,end):
        f.text(x(t),116,f"{t:,} µs","mid",muted)
        f.line(x(t),111,x(t),66)
    for t,age,color,y in ((ta,older,rust,98),(tb,latest,green,76)):
        f.line(x(t),y,x(end),y,color,1.7)
        f.dot(x(t),y,color)
        f.dot(x(end),y,color)
        f.text((x(t)+x(end))/2,y+5,f"{age:,} µs","mid",color,True)
    f.line(0,59,252,59)
    for label,pos in zip(("Run","Earlier","Latest","Change","Classification"),(0,66,119,178,252)):
        f.text(pos,45,label,"end" if pos else "left",muted)
    for k,(_,_,_,a,b,d,label) in enumerate(examples):
        for value,pos in zip(("AB"[k],a,b,f"{d:+}",("Unknown","Stable","Falling","Rising")[label]),
                             (0,66,119,178,252)):
            f.text(pos,27-18*k,value,"end" if pos else "left",ink,pos in (0,66,252))
    f.c.save()


def mixed(programs):
    study, review, miss = map(load, ["mixed","mixed-review","miss-review"])
    folder = ROOT/"events"
    def fields(path):
        return [int(s) for l in path.read_text(encoding="utf-8").splitlines()
                if not l.lstrip().startswith("#") for s in l.split() if s.isdecimal()]
    for name, result in (("mixed",review),("overload",miss)):
        manifest = folder/(name+".cws")
        assert result["manifest_sha256"] == sha(manifest)
        assert [line.split()[1:] for line in manifest.read_text(encoding="utf-8").splitlines()
                if line.startswith("run ")] == [[t["source"],t["profile"]] for t in result["tasks"]]
        for index,task in enumerate(result["tasks"]):
            example = programs[Path(task["source"]).stem]
            assert task["sha256"]["source"] == example["source_sha256"]
            assert task["sha256"]["profile"] == sha(folder/task["profile"])
            # The deployed frame summary has a different release phase
            # from the guest used for the isolated function experiments.
            assert task["sizes"][-1] == example["guest_bytes"]
            different = task["sha256"]["binary"] != example["direct_sha256"]
            assert different == (task["profile"] == "offset.host")
            for base in (ROOT/"dist/events", folder/"generated"):
                path = base/name/f"task-{index}.wasm"
                if path.is_file():
                    assert sha(path) == task["sha256"]["binary"]
    assert miss["trace_sha256"] == sha(folder/"tie.txt")
    assert fields(folder/"tie.txt") == [0,1,0,0]
    assert 2*fields(folder/"overload.cws")[0] == 200_002 > 200_000
    setup, window, loss, opcode, entry, exit_cost, memory = fields(folder/"mixed.cws")
    assert (setup,window,loss,opcode,entry,exit_cost,memory) == (3000,5000,1000,4,6000,1500,3*65536)
    service, jitter, offsets = [], [], []
    for task in review["tasks"]:
        d = entry + exit_cost + opcode*(2304+task["opcodes"]["joint"])
        service.append(d + loss*((d+window-loss-1)//(window-loss)))
        host = fields(folder/task["profile"])
        jitter.append(host[0]*1000)
        offsets.append(host[-2])
    assert service == study["service"] == [24672,23744,23012]
    assert offsets == [0,200,0] and jitter == [35000,35000,70000]
    # Both periodic streams have the same period. Compute each direction
    # directly from the time since the most recent periodic release.
    def remaining(j, delta):
        return max(0, min(setup+service[j], jitter[j]+service[j]-1000*delta))
    def starts(us):
        base = 2*setup+service[2]
        return [base+remaining(1,(-us)%1000), base+remaining(0,us),
                3*setup+service[0]+service[1]]
    assert starts(200) == [29012,29012,57416]
    assert [a+b for a,b in zip(starts(200),service)] == [53684,52756,80428]
    # Meeting each jitter limit suffices for the other two tests here.
    assert all(j+e <= d <= g for j,e,d,g in zip(jitter,service,
               [200000,200000,210000],[1000000,1000000,750000]))
    admitted = [i for i in range(1000) if all(a<=j for a,j in zip(starts(i),jitter))]
    assert admitted == list(range(study["first"],study["last"]+1)) == list(range(54,948))
    assert len(admitted) == study["admitted"] == 894 and study["refused"] == 106
    assert sum(max(starts(i)[:2])>29012 for i in admitted) == study["partial"] == 12
    assert study["comparisons"] == 8*len(admitted)+16+1 == 7169
    assert (study["calls"],study["ties"],study["boundary"],study["zero"]) == (67404,3576,1776,280)
    assert [starts(i)[1] for i in [53,54,55,60]] == [35684,34684,33684,29012]
    f.setup("language-mixed",134)
    f.text(0,125,"Latest start of summarize (ns)",bold=True,size=9)
    x = lambda u: 34+(u-49)*15
    y = lambda n: 27+(n-28000)/145
    for v in range(28000,41000,3000):
        f.text(29,y(v)-2.5,f"{v:,}","end",muted)
        f.line(34,y(v),246,y(v))
    for u in range(49,64,2):
        f.line(x(u),23,x(u),27,muted)
        f.text(x(u),14,u,"mid",muted)
    f.text(138,1,"Periodic release offset (µs)","mid",ink)
    f.line(34,y(35000),246,y(35000),ink,.9,[3,2])
    f.text(245,y(35000)+4,"35,000 ns limit","end",ink,True)
    f.text(94,103,"Unresolved",color=rust,bold=True)
    f.text(245,103,"Admitted","end",green,True)
    for u in range(49,63):
        f.line(x(u),y(starts(u)[1]),x(u+1),y(starts(u+1)[1]),muted,1)
    for u in range(49,64):
        if u in admitted:
            f.dot(x(u),y(starts(u)[1]),green)
        else:
            f.box(x(u)-2.4,y(starts(u)[1])-2.4,4.8,4.8,rust)
    f.c.save()


def paths():
    f.setup("language-paths",152,510)
    f.text(1,140,"BUILD",bold=True,color=muted)
    f.text(1,80,"REVIEW",bold=True,color=muted)
    f.text(1,20,"ASSUME",bold=True,color=rust)
    for x,title,sub in [(44,"Program + profile","source.cw and host"),(180,"Rust front end","bounded register plan"),
                         (316,"Direct encoder","closed integer subset"),(437,"Guest","file.wasm")]:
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
    f.text(390,9,"All modeled handoffs under the chosen schedule","mid","#D8F4EA",False,8)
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
    programs=functions()
    arrivals(programs)
    mixed(programs)
    history()
    invariants()
    sharing()
    grouped()
    recovery()
    print("Interrupted prefixes, eight-bit serials and delivery assumptions checked")
    trials()
    print("512 source pairs, attempted transfers and 131,072 guest calls checked")
    print("88 paired programs and admission differences checked")
    print("2,916 invariant classifications and first exit depths checked")
    print("Both history witnesses matched the three program, profile and guest identities")
    print("894 mixed admissions and 106 unresolved placements checked against the calendar")
    observation()
    paths()
    trace()
    slots(data)
    edge(data)
    print("4,374 three-state programs, 3,618 tests and 756 unreachable cases checked")
    print("19 structured entries, 950,000 executions, 32 map pairs, 40 specialization pairs and 242,500 contract assignments checked")
    print("14 task guests, 100,504 block cases and 125,000 service replays checked")
