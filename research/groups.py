"""Measure two complete grouped checks. No target execution times are sampled.

Run in a trusted working copy. --measure writes a new record at the supplied
path. --check validates the deterministic accounting and the published trial
arithmetic without treating elapsed times as reproducible constants.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import platform
import statistics
import subprocess
import time

ROOT = Path(__file__).resolve().parents[1]
RESULT = ROOT/"research/results/group-trials.json"
WORK = ROOT/"research/results/group-work.json"
FILES = ["projects/wire/pixel.cwp", "projects/wire/elapsed.cwp"]
MODES = {"fresh":["--fresh"], "reuse":[]}
ORDER = [list(MODES)[::direction] for direction in (1,-1,1,-1,1,-1)]


def require(ok, message):
    if not ok:
        raise ValueError(message)


def command(*args):
    p = subprocess.run(args,cwd=ROOT,capture_output=True,timeout=2400)
    if p.returncode:
        raise RuntimeError((p.stdout+p.stderr).decode("utf-8","replace")[-2000:])
    return p.stdout.replace(b"\r\n",b"\n")


def verify(cli, mode, *flags):
    return command(cli,"verify",FILES[0],"--with",FILES[1],*MODES[mode],*flags)


def accounting(cli):
    rows = {}
    prefixes = []
    for mode in MODES:
        plan = verify(cli,mode,"--plan").decode("ascii").strip().splitlines()[2:]
        table = [line.split("\t") for line in plan]
        require(len(table)==10 and sum(r[5]=="entry" for r in table)==2,"wrong source pair")
        new = [r for r in table if r[5]!="reuse"]
        s = verify(cli,mode,"--lean").rstrip(b"\n")+b"\n"
        prefixes.append(s.split(b"\n",1)[1].split(b"namespace GroupProof.Document1",1)[0])
        require(s.count(b"theorem first : seeded old Scan.program")==len(new),"missing seed proof")
        require(s.count(b"ClockwingReuse.transfer (k :=")==len(table)-len(new),"wrong transfer count")
        rows[mode] = dict(definitions=len(table), fresh=len(new), reused=len(table)-len(new),
                          fresh_instructions=sum(int(r[3]) for r in new), proof_bytes=len(s))
    require(prefixes[0]==prefixes[1],"the verification contexts differ")
    return dict(inputs={p.name:hashlib.sha256(p.read_bytes()).hexdigest()
                        for p in sorted((ROOT/"projects/wire").glob("*.cw*")) if p.suffix in (".cw",".cwp")},
                prelude_bytes=len(prefixes[0]), modes=rows)


def stats(trials):
    require(len(trials)==len(ORDER),"expected six pairs")
    for trial,order in zip(trials,ORDER,strict=True):
        require([r["mode"] for r in trial]==order,"wrong mode order")
        require(all(type(r["ms"]) is int and r["ms"]>0 for r in trial),"invalid duration")
    times = {key:[r["ms"] for pair in trials for r in pair if r["mode"]==key] for key in MODES}
    deltas = [a-b for a,b in zip(times["fresh"],times["reuse"],strict=True)]
    return {key:dict(min_ms=min(xs),median_ms=statistics.median(xs),max_ms=max(xs))
            for key,xs in {**times,"fresh_minus_reuse":deltas}.items()}


def measure(cli, path, work):
    require(not path.exists(),"choose a new path for the trial file")
    info = dict(os=platform.system(),machine=platform.machine(),logical_cpus=os.cpu_count(),
                python=platform.python_version(),clockwing=command(cli,"--version").decode().strip(),
                lean=command("lean","--version").decode().strip(),z3=command("z3","--version").decode().strip(),
                lean_num_threads=os.environ.get("LEAN_NUM_THREADS"))
    trials = []
    for i,order in enumerate(ORDER,1):
        pair = []
        for mode in order:
            start = time.perf_counter_ns()
            reply = verify(cli,mode)
            elapsed = round((time.perf_counter_ns()-start)/1_000_000)
            row = work["modes"][mode]
            require(f"{row['fresh']} fresh".encode() in reply and
                    f"{row['reused']} reused".encode() in reply and
                    reply.count(b".LibraryProof.verified")==2,"verification failed")
            pair.append(dict(mode=mode,ms=elapsed))
            print(i,mode,elapsed,"ms",flush=True)
        trials.append(pair)
    result = dict(work=work,environment=info,pairs=trials,summary=stats(trials))
    with path.open("x",encoding="utf-8",newline="\n") as out:
        json.dump(result,out,indent=2)
        out.write("\n")
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--kit",action="store_true")
    flags = parser.add_mutually_exclusive_group(required=True)
    flags.add_argument("--measure",type=Path,metavar="OUTPUT")
    flags.add_argument("--check",action="store_true")
    flags.add_argument("--accounting",type=Path,metavar="OUTPUT")
    args = parser.parse_args()
    cli = ROOT/("" if args.kit else "target/release")/("clockwing.exe" if os.name=="nt" else "clockwing")
    work = accounting(cli)
    if args.check:
        result = json.loads(RESULT.read_bytes())
        current = json.loads(WORK.read_bytes())
        version = command(cli,"--version").decode().strip()
        require(current==dict(version=version,work=work),"the current proof size, source or obligations changed")
        # Preserve the measured builds verbatim. Later releases can extend the
        # shared verification context without changing this experiment.
        old = result["work"]
        require(result["environment"]["clockwing"]=="0.8.8","wrong measurement release")
        require(old["inputs"]==work["inputs"],"the paired source files changed")
        for mode in MODES:
            for field in ("definitions","fresh","reused","fresh_instructions"):
                require(old["modes"][mode][field]==work["modes"][mode][field],
                        f"different obligations in {mode} mode")
        require(old["prelude_bytes"]==261948 and old["modes"]["fresh"]["proof_bytes"]==337749
                and old["modes"]["reuse"]["proof_bytes"]==317289,"changed historical proof sizes")
        require(result["summary"]==stats(result["pairs"]),"inconsistent trial arithmetic")
    elif args.accounting:
        version = command(cli,"--version").decode().strip()
        with args.accounting.open("x", encoding="utf-8", newline="\n") as out:
            json.dump(dict(version=version,work=work),out,indent=2)
            out.write("\n")
        return
    else:
        result = measure(cli,args.measure,work)
    print(json.dumps(dict(work=work,summary=result["summary"]),indent=2))


if __name__ == "__main__":
    main()
