"""Build the shared-processor examples from project inputs.

The standalone proofs are fresh output from this compiler, even when
checking a downloaded kit. No provided script is passed through to Lean.
"""
import argparse
import os
from pathlib import Path
import shutil
import subprocess
from tempfile import TemporaryDirectory
from delivery import AXIOMS
import re

ROOT = Path(__file__).resolve().parents[1]
BINARY = "clockwing.exe" if os.name == "nt" else "clockwing"
NAMES = {"control":3, "strict":1, "complete":1}


def run(args, *, bad=None, data=None):
    cmd=list(map(str,args))
    p=subprocess.run(cmd,cwd=ROOT,input=data,capture_output=True,timeout=1400)
    log=(p.stdout+p.stderr).decode("utf-8","replace")
    if bad:
        if p.returncode!=1 or bad not in log:
            raise RuntimeError(f"expected rejection of {cmd[:4]} for {bad}: {log[-750:]}")
    elif p.returncode:
        raise RuntimeError(f"{cmd[:4]} failed: {log[:750]} ... {log[-1100:]}")
    return log


def files(name):
    names=["schedule.txt","System.lean"]+[f"task-{i}.wasm" for i in range(NAMES[name])]
    return names+["Boundary.lean"] if name=="strict" else names


def check_boundary(script):
    text=run(["lean","--tstack=65536","-j1","--stdin"],data=script)
    seen=set()
    for line in text.splitlines():
        if not line.strip():
            continue
        match=re.fullmatch(r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[(.*)\])",line.strip())
        if not match or (match[2] and set(match[2].split(", ")) - AXIOMS):
            raise RuntimeError("unexpected proof diagnostic: "+line[:200])
        seen.add(match[1])
    if not {"Job0.Origin.from_source","Deployment.deadlines","Boundary.boundary","Boundary.overrun"}<=seen:
        raise RuntimeError("missing deadline witness")
    print("Lean checked the 58,000 ns boundary and one-nanosecond overrun",flush=True)


def supplement():
    # Tie the witnessed overrun to the bytes of the actual refused manifest.
    late=list((ROOT/"systems/late.cws").read_bytes())
    literal=f"def refusedManifest : List Nat := {late}\n".encode()
    return literal+(ROOT/"systems/Boundary.lean.inc").read_bytes()


def generate(cli, out, verify=False, compare=False):
    for name in NAMES:
        with TemporaryDirectory() as work:
            args=[cli, "system", f"systems/{name}.cws"]
            folder=Path(work)/name
            run([*args,"--emit",folder])
            if verify:
                run([*args,"--emit",folder],bad="expected a new directory")
                run([*args,"--check",folder])
                print(f"{name}: all deadlines checked against source, host, guest bytes and processor supply",flush=True)
            if name=="strict":
                source=(folder/"System.lean").read_bytes()
                proof=source+b"\n"+supplement()
                (folder/"Boundary.lean").write_bytes(proof)
                if verify:
                    check_boundary(proof)
            dest=out/"systems"/name if not compare else out/name
            if not compare:
                dest.mkdir(parents=True,exist_ok=True)
            for file in files(name):
                if not compare:
                    shutil.copyfile(folder/file, dest/file)
                if (folder/file).read_bytes()!=(dest/file).read_bytes():
                    raise RuntimeError(f"stale system artifact: {dest/file}")
            if verify:
                # The CLI must compare the exact data before running any checker.
                for file,reason in [("System.lean","certificate differs"),("schedule.txt","schedule.txt differs"),
                                    (f"task-{NAMES[name]-1}.wasm","differs from the direct build")]:
                    path=folder/file
                    data=path.read_bytes()
                    path.write_bytes(data+b"\n")
                    run([*args,"--check",folder],bad=reason)
                    path.write_bytes(data)
    run([cli,"system","systems/late.cws"],bad="publication needs 8001 ns")
    print("Rejected the extra nanosecond on the publication path",flush=True)
    for name in ("streams","mixed","overload"):
        dest=(ROOT/"events/generated" if compare else out/"events")/name
        queued(cli,name,dest,verify,compare)


def queued(cli,name,dest,verify=False,compare=False):
    mode="events" if name=="streams" else "mixed"
    args=[cli, mode, f"events/{name}.cws"]
    miss=name=="overload"
    inputs={"streams":"arrivals.txt","mixed":"mixed.txt","overload":"tie.txt"}
    trace="events/"+inputs[name]
    if miss:
        run(args,bad="Admission inconclusive")
        args += ["--witness",trace]
    proof,report=("Miss.lean","miss.txt") if miss else ("System.lean","schedule.txt")
    with TemporaryDirectory() as work:
        folder=Path(work)/name
        run([*args,"--emit",folder])
        files=[proof,report,"task-0.wasm","task-1.wasm"]
        if name=="mixed":
            files.append("task-2.wasm")
        if not miss:
            timeline=run([*args,"--simulate",trace])
            (folder/"timeline.txt").write_bytes(timeline.replace("\r\n","\n").encode())
            files.append("timeline.txt")
        if not compare:
            dest.mkdir(parents=True,exist_ok=True)
        for file in files:
            if not compare:
                shutil.copyfile(folder/file,dest/file)
            if (folder/file).read_bytes()!=(dest/file).read_bytes():
                raise RuntimeError(f"stale FIFO artifact: {dest/file}")
        if verify:
            result=run([*args,"--check",folder])
            theorem="Deployment.refuted" if miss else "Deployment.deadlines"
            if theorem not in result:
                raise RuntimeError("missing theorem "+theorem)
            print(name, theorem, flush=True)
            for file in [proof,report]+[x for x in files if x.endswith(".wasm")]:
                reason="certificate differs" if file==proof else report+" differs" if file==report else "differs from the direct build"
                path=folder/file
                data=path.read_bytes()
                path.write_bytes(data+b"\n")
                run([*args,"--check",folder],bad=reason)
                path.write_bytes(data)


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--kit",action="store_true")
    parser.add_argument("--verify",action="store_true")
    options=parser.parse_args()
    generate((ROOT if options.kit else ROOT/"target/release")/BINARY,
             ROOT/"systems/generated" if options.kit else ROOT/"dist",options.verify,options.kit)
