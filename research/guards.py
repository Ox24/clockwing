"""Exhaust every accepted last-offer tick, then stop the sender.

Synthetic images exercise only the independent guard. They do not have to
satisfy the application. The Rust guard advances one edge at a time. This
script checks its decisions against a closed form using the timing object.
"""
from argparse import ArgumentParser
import csv
import io
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/"validation"))
from guard import Contract, require

EXE = "clockwing" + (".exe" if os.name == "nt" else "")
OUTPUT = ROOT/"research/results"


def trials(cli, task, host, timing, trace):
    c = Contract(timing.read_bytes())
    # In the benchmark programs, writes follow declaration order. Require
    # a distinct image so we can actually observe command replacement.
    idle = [seed for _,_,_,seed in c.ports.values()]
    offered = [lo if lo != seed else hi for _,lo,hi,seed in c.ports.values()]
    require(offered != idle, "need a nonfallback image")
    values = " ".join(map(str,offered))
    phase = (-c.first)%c.period
    age = c.fresh-c.due
    for t in range(1,c.cut+1):
        trace.write_text(f"{phase} arm 1 {age}\n"
                         f"{phase+t} submit 1 0 0 {values}\n"
                         f"{phase+c.period} sample {age}\n"
                         f"{phase+c.period+c.due-1} observe\n"
                         f"{phase+c.period+c.due} observe\n",encoding="ascii")
        text = subprocess.check_output([cli,"guard",task,host,"--replay",trace],
                                       timeout=10,encoding="utf-8")
        rows = [r.split() for r in text.splitlines()[1:]]
        commits = [int(r[0])-phase for r in rows if r[7]=="1"]
        faults = [int(r[0])-phase for r in rows if r[4]!="Ok"]
        require(commits==[c.due] and faults==[c.period+c.due], f"unexpected edges {rows}")
        pub, stop = commits[0], faults[0]
        require([int(r[0])-phase for r in rows] == [0,t,pub,c.period,stop-1,stop],
                "unexpected observation time")
        for r in rows:
            time = int(r[0])-phase
            flags = [time in (0,c.period), time==t, time==pub]
            require(list(map(int,r[5:8]))==flags, f"unexpected control flags {r}")
            require(list(map(int,r[1:4]))==[time%c.period,1,int(time>=c.period)], "ticket")
            require(r[4]==("Missing" if time==stop else "Ok"), "wrong fault")
            require(list(map(int,r[8:]))==(offered if pub<=time<stop else idle), "visible data")
        yield dict(task=task.stem, period_us=c.period, cutoff_us=c.cut, due_us=c.due,
                   offer_us=t, published_us=pub, fallback_us=stop, gap_us=stop-t,
                   held_ticks=stop-pub, release_age_us=age,
                   snapshot_age_at_last_held_tick_us=age+stop-1)


def experiment(cli, kit):
    rows, summary = [], {}
    with tempfile.TemporaryDirectory() as work:
        for folder in ("examples","networks"):
            for src in sorted((ROOT/folder).glob("*.cw")):
                if folder=="examples":
                    host=ROOT/"profiles"/("pac.host" if src.stem=="diverter" else "local.host")
                    gen=ROOT/("generated" if kit else "dist")
                else:
                    host=src.with_suffix(".host")
                    gen=ROOT/("networks/generated" if kit else "dist/networks")
                batch=list(trials(cli,src,host,gen/src.stem/"Timing.lean",Path(work)/"test.guard"))
                row=batch[0]
                gaps=[r["gap_us"] for r in batch]
                p,cut,due = (row[key] for key in ("period_us","cutoff_us","due_us"))
                require(gaps==list(range(p+due-1,p+due-cut-1,-1)), "gap set is incomplete")
                summary[src.stem]=dict(period_us=p,cutoff_us=cut,due_us=due,offers=len(gaps),
                                       min_gap_us=min(gaps),max_gap_us=max(gaps),
                                       max_snapshot_age_us=row["snapshot_age_at_last_held_tick_us"])
                print(src.stem, len(gaps), "offer offsets, gap", min(gaps), "to", max(gaps))
                rows.extend(batch)
    print(len(rows), "two-release experiments")
    out = io.StringIO()
    writer=csv.DictWriter(out,fieldnames=rows[0].keys(),lineterminator="\n")
    writer.writeheader()
    writer.writerows(rows)
    return {"guard-intervals.csv":out.getvalue(),
            "guard-intervals.json":json.dumps(summary,indent=2,sort_keys=True)+"\n"}


def main():
    parser=ArgumentParser(description=__doc__)
    parser.add_argument("--check",action="store_true",help="compare to recorded observations")
    parser.add_argument("--kit",action="store_true",help="use the unpacked executable and generated files")
    args=parser.parse_args()
    cli=(ROOT if args.kit else ROOT/"target/release")/EXE
    for filename,data in experiment(cli,args.kit).items():
        if args.check:
            require((OUTPUT/filename).read_bytes()==data.encode(),"changed observations "+filename)
        else:
            (OUTPUT/filename).write_bytes(data.encode())


if __name__=="__main__":
    main()
