"""Recheck three data files with the fixed Lean reader and proof.

Run from a trusted copy of Clockwing. Only source, profile and direct Wasm
are supplied by the controller author. The proof script is fixed here.
"""
import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
SCRIPT = ROOT / "tools/Review.lean"
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
CHECKS = {"code", "config", "safe", "verified", "encoded", "decoded", "feasible", "result"}
FILES = (("source", 65536), ("profile", 16384), ("binary", 65536))


class Rejected(Exception):
    """The independent reader could not establish the requested statement."""


def prepare():
    # Build only the local Lean modules. There is no invocation of Cargo,
    # Clockwing, an SMT solver or a WebAssembly runtime.
    p = subprocess.run(["lake", "build", "FirstScan", "ReviewInput", "Intervals"], cwd=ROOT,
                       capture_output=True, timeout=600)
    if p.returncode:
        raise Rejected((p.stdout+p.stderr).decode("utf-8", "replace")[-2000:])


def load_file(path, limit):
    if not path.is_file():
        raise Rejected(f"expected a regular file at {path}")
    with path.open("rb") as f:
        data = f.read(limit+1)
    if not 0 < len(data) <= limit:
        raise Rejected(f"expected 1 to {limit} bytes for {path.name}")
    return data


def evidence(log):
    required = set(CHECKS)
    limits = None
    sizes = None
    for line in log.splitlines():
        if not line.strip():
            continue
        if line.startswith("Read "):
            if not re.fullmatch(r"Read \d+ source, \d+ host and \d+ module bytes\.", line):
                raise Rejected("malformed byte counts")
            sizes = list(map(int, re.findall(r"\d+", line)))
            continue
        if re.fullmatch(r"\d+ instructions, \d+ cells, \d+ instances\.", line):
            continue
        if line.startswith("Candidate guest limits "):
            if not re.fullmatch(r"Candidate guest limits \d+ before, \d+ after, \d+ jointly\.", line):
                raise Rejected("malformed operation count")
            limits = list(map(int, re.findall(r"\d+", line)))
            continue
        m = re.fullmatch(r"'Review\.(\w+)' (?:does not depend on any axioms|depends on axioms: \[(.*)\])",line)
        if not m or m[1] not in required or (m[2] and set(m[2].split(", ")) - AXIOMS):
            raise Rejected(f"unexpected Lean output: {line[:260]}")
        required.remove(m[1])
    if required or limits is None or sizes is None:
        raise Rejected(f"incomplete proof log, missing {sorted(required)}")
    return sizes, limits


def review(task, profile, binary, example=None):
    data = {key: load_file(Path(path), cap)
            for path, (key,cap) in zip((task,profile,binary),FILES,strict=True)}
    env = os.environ.copy()
    env.pop("CW_EXAMPLE",None)
    if example is not None:
        if len(example) > 2048 or not re.fullmatch(r"[0-9]+(?:,-?[0-9]+)*", example):
            raise Rejected("expected an unsigned offset and comma-separated input integers")
        env["CW_EXAMPLE"] = example
    # Freeze all three byte strings. The exact bytes used for each digest
    # go to Lean, even if a caller replaces a source file during the check.
    with tempfile.TemporaryDirectory() as work:
        for key, raw in data.items():
            dest = Path(work)/key
            dest.write_bytes(raw)
            env["CW_"+key.upper()] = str(dest.resolve())
        p = subprocess.run(["lake","env","lean","--tstack=65536","-j1",str(SCRIPT)],
                           cwd=ROOT,env=env,capture_output=True,timeout=420)
    log = (p.stdout+p.stderr).decode("utf-8","replace")
    if p.returncode:
        errors = [line for line in log.splitlines() if "error:" in line]
        head = errors[0] if errors else log.strip().split("\n")[0]
        if "decide" in head and "FirstScan" in log:
            head += "\nCheck the sample at initialization. Use --example OFFSET,VALUE,... for a different witness."
        raise Rejected(head[:500]+"\n"+log[:1050])
    sizes, limits = evidence(log)
    if sizes != list(map(len,data.values())):
        raise Rejected("read sizes disagree with the supplied data")
    return {"sha256":{k:sha256(v).hexdigest() for k,v in data.items()},
            "sizes":dict(zip(data,sizes,strict=True)),
            "opcodes":dict(zip(("begin","finish","joint"),limits,strict=True)),
            "sample":example if example else "offset 0, nearest input values to zero",
            "theorem":"Review.result"}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("task",type=Path)
    parser.add_argument("profile",type=Path)
    parser.add_argument("binary",type=Path)
    parser.add_argument("--example",help="snapshot offset in microseconds followed by input values in declaration order, e.g. 0,1,-2")
    parser.add_argument("--json",action="store_true",help="report digests, byte counts and guest limits for a successful check")
    args = parser.parse_args()
    try:
        prepare()
        report = review(args.task,args.profile,args.binary,args.example)
    except (OSError,Rejected,subprocess.TimeoutExpired) as e:
        sys.exit(f"NOT VERIFIED\n{e}")
    if args.json:
        print(json.dumps(report,indent=2))
    else:
        print("Lean checked the source, host assumptions, initial witness and direct WebAssembly file.")
        for k,digest in report["sha256"].items():
            print(f"{k:7} {report['sizes'][k]:5} bytes  {digest}")
        print("Guest opcodes up to {begin} before, {finish} after, {joint} jointly.".format(**report["opcodes"]))
        print("Scope is the closed guest model. Time depends on the declared host bounds.")


if __name__ == "__main__":
    main()
