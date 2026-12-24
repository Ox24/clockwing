"""Replay the source edits and state tables used in the language paper."""
from argparse import ArgumentParser
import json
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

ROOT=Path(__file__).resolve().parents[1]
OUT=ROOT/"research/results/language.json"
HOST="profiles/local.host"
BASE={"thermal":"examples","merge":"blocks","stereo":"blocks","pair":"blocks"}
ROWS={"thermal":(2,332),"merge":(8,64),"pair":(1516,66704)}
EDITS=[
    ("property","thermal","temp < 65","temp < 64","Postcondition failed on release 1"),
    ("caller","merge","east = east && clear","east = east","Assertion failed on release 1"),
    ("deadline","thermal","deadline 200","deadline 57","deadline"),
    ("equality","thermal","deadline 200","deadline 58","ADMITTED"),
]


def run(kit):
    path=ROOT if kit else ROOT/"target/release"
    cli=path/("clockwing.exe" if os.name=="nt" else "clockwing")
    def execute(*args,code=0):
        r=subprocess.run([cli,*args],cwd=ROOT,capture_output=True,timeout=60)
        log=(r.stdout+r.stderr).decode("utf-8").replace("\r\n","\n").strip()
        if r.returncode!=code:
            raise RuntimeError(f"{args} returned {r.returncode}\n{log}")
        return log
    rows={}
    for name,group in BASE.items():
        f=f"{group}/{name}.cw"
        data={"check":execute("check",f,HOST)}
        data["explore"]=execute("prove",f,code=int(name=="stereo"))
        if name in ROWS:
            assert f"{ROWS[name][0]} reachable states · {ROWS[name][1]} transitions" in data["explore"]
        else:
            assert data["explore"]=="INCONCLUSIVE after 100000 transitions (budget)"
        trace=f"{group if group=='blocks' else 'traces'}/{name}.trace"
        data["trace"]=execute("run",f,HOST,trace).splitlines()
        rows[name]=data
    changes={}
    with TemporaryDirectory() as work:
        for label,name,old,new,expected in EDITS:
            source=(ROOT/BASE[name]/f"{name}.cw").read_text(encoding="utf-8")
            assert source.count(old)==1
            file=Path(work)/f"{name}.cw"
            file.write_bytes(source.replace(old,new).encode("utf-8"))
            if label in ("deadline","equality"):
                log=execute("check",file,HOST,code=int(label=="deadline"))
            else:
                log=execute("prove",file,code=1)
            assert expected in log, log
            changes[label]=log
    return {"programs":rows,"edits":changes}


if __name__=="__main__":
    p=ArgumentParser()
    p.add_argument("--kit",action="store_true")
    p.add_argument("--check",action="store_true")
    args=p.parse_args()
    evidence=run(args.kit)
    if args.check:
        if evidence!=json.loads(OUT.read_bytes()):
            raise RuntimeError("paper examples differ from recorded results")
    else:
        OUT.write_bytes((json.dumps(evidence,indent=2,sort_keys=True,ensure_ascii=False)+"\n").encode())
    print("Replayed four programs and four source edits")
