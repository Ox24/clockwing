"""Generate and review the two deployments of the retained sample project."""
import argparse
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
BINARY = "clockwing.exe" if os.name == "nt" else "clockwing"
PROJECT = ROOT / "projects/trend"
FILES = ("schedule.txt", "System.lean", "task-0.wasm", "task-1.wasm", "task-2.wasm",
         "Route.lean", "report.txt", "first.csv", "second.csv", "lost.csv")


def call(cli, *args, bad=None):
    cmd = [str(x) for x in (cli, *args)]
    p = subprocess.run(cmd, cwd=PROJECT, capture_output=True, timeout=1800)
    if bad:
        if p.returncode != 1 or bad not in p.stderr:
            raise RuntimeError(f"expected refusal of {cmd[1:4]} for {bad}: {p.stderr[-450:]}")
    elif p.returncode:
        raise RuntimeError(f"{cmd[1:4]} failed: {(p.stdout+p.stderr)[-1000:]}")
    return p.stdout.replace(b"\r\n", b"\n")


def generate(cli, out, verify=False, compare=False):
    cli = Path(cli).resolve()
    route = ("route", "trend.route")
    shared = ("system", "shared.cws")
    with TemporaryDirectory() as work:
        folder = Path(work) / "deployment"
        call(cli, *shared, "--emit", folder)
        proof = call(cli, *route, "--lean")
        (folder / "Route.lean").write_bytes(proof)
        (folder / "report.txt").write_bytes(call(cli, *route))
        for name in ("first", "second", "lost"):
            original = call(cli, *route, "--replay", name+".trace")
            lineage = call(cli, *route, "--lineage", name+".trace")
            prefix = [b",".join(row.split(b",")[:11]) for row in lineage.splitlines()]
            if prefix != original.splitlines():
                raise RuntimeError("The route diagnostics changed the execution")
            (folder / (name+".csv")).write_bytes(lineage)
        if verify:
            # Compare before invoking any proof checker. The supplied bytes
            # never become a Lean input, even on a successful comparison.
            changed = Path(work) / "changed.lean"
            changed.write_bytes(proof + b"\n")
            call(cli,*route,"--check",changed,bad=b"certificate differs")
            call(cli,*route,"--check",folder/"Route.lean")
            print("Route generation, current age and lookback checked", flush=True)
            call(cli,*shared,"--check",folder)
            print("Separate processor deployment and all three guests checked",flush=True)
        if not compare:
            out.mkdir(parents=True,exist_ok=True)
        for name in FILES:
            expected = (folder/name).read_bytes()
            if not compare:
                (out/name).write_bytes(expected)
            if (out/name).read_bytes() != expected:
                raise RuntimeError(f"Stale retained sample artifact {name}")
    print("Both deployments and all three traces reproduced",flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--kit",action="store_true",help="compare an extracted native kit")
    parser.add_argument("--verify",action="store_true",help="check proofs with Lean and Z3")
    args = parser.parse_args()
    binary = ROOT if args.kit else ROOT/"target/release"
    out = PROJECT/"generated" if args.kit else ROOT/"dist/trend"
    generate(binary/BINARY, out, args.verify, args.kit)


if __name__ == "__main__":
    main()
