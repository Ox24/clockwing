"""Observational desktop probe. Results intentionally vary from run to run."""
import csv
import json
import math
from pathlib import Path
import platform
import subprocess
import sys


def report(rows):
    def describe(ns):
        s = sorted(ns)
        return dict(median=s[math.ceil(.5*len(s))-1],
                    p99=s[math.ceil(.99*len(s))-1], maximum=s[-1])
    counts = dict(cycles=len(rows), beyond_jitter=0, late=0, beyond_deadline=0,
                  above_tail=0, accepted_beyond_deadline=0)
    for r in rows:
        t = r["wake_ns"] + r["prepare_ns"]
        end = t + r["finish_ns"]
        counts["beyond_jitter"] += r["wake_ns"] > 20000
        counts["late"] += r["status"] == "Late"
        counts["beyond_deadline"] += end > 180000
        counts["above_tail"] += r["finish_ns"] > 10000
        counts["accepted_beyond_deadline"] += r["status"] == "Ok" and end > 180000
        assert (r["status"] == "Late") == (t > 170000)
    for col in ["wake_ns", "prepare_ns", "finish_ns"]:
        counts[col] = describe([r[col] for r in rows])
    return counts


def summarize(path):
    with path.open() as f:
        rows=[{k: int(v) if k != "status" else v for k,v in row.items()}
              for row in csv.DictReader(f)]
    assert len(rows)==5000 and [r["cycle"] for r in rows] == list(range(1,5001))
    return rows, report(rows)


if __name__=="__main__":
    out = Path(sys.argv[1] if len(sys.argv)>1 else "tmp/probe")
    out.mkdir(exist_ok=True,parents=True)
    subprocess.run(["cargo","build","--example","probe","--release","--locked"],check=True)
    full=[]
    data=dict(system=platform.system(),machine=platform.machine(),
              rust=subprocess.check_output(["rustc","--version"],text=True).strip(),runs=[])
    for run in range(1,4):
        path=out/f"run{run}.csv"
        raw=subprocess.check_output(["cargo","run","-q","--release","--locked","--example","probe"])
        path.write_bytes(raw.replace(b"\r\n",b"\n"))
        rows,counts=summarize(path)
        data["runs"].append(counts)
        full.extend(rows)
    data["pooled"]=report(full)
    (out/"observations.json").write_bytes((json.dumps(data,indent=2)+"\n").encode())
    print(data["pooled"])
