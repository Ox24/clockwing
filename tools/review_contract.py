"""Review a claim about a Clockwing contract using the source and Lean alone.

The default request is uniqueness. To verify a different permitted result,
supply --case and --alternative as comma-separated integer lists. No proof,
solver output, controller binary, compiler or host profile is consumed.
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
import review


def prepare():
    run = subprocess.run(["lake", "build", "ReviewInput", "Projection", "Intervals"], cwd=review.ROOT,
                         capture_output=True, timeout=600)
    if run.returncode:
        raise review.Rejected((run.stdout + run.stderr).decode("utf-8", "replace")[-2000:])


def proof(state, alternative, packed=False):
    folder = review.ROOT / "tools"
    header = (folder / "ReviewContract.lean").read_text(encoding="utf-8")
    scope = "def incl := true" if state else "def incl := false"
    scope += "\ndef rawView := " + ("true" if packed else "false")
    end = "Alternative.lean.inc" if alternative else "Unique.lean.inc"
    view = (folder / "ReviewView.lean.inc").read_text(encoding="utf-8")
    return "\n".join((header, scope, view, (folder / end).read_text(encoding="utf-8"))).encode()


def evidence(log, size, alternative):
    pending = {"code", "listed", "layout", "safe", "feasible", "valid", "interpretation", "values"}
    pending.update(("lengths", "witness", "alternatives") if alternative
                   else ("unique", "determined"))
    count = 0
    for line in log.splitlines():
        if line == f"Read {size} source bytes.":
            count += 1
        elif line.strip():
            match = re.fullmatch(r"'ReviewContract\.(\w+)' (?:does not depend on any axioms|depends on axioms: \[(.*)\])", line)
            if (not match or match[1] not in pending or
                    (match[2] and set(match[2].split(", ")) - review.AXIOMS)):
                raise review.Rejected(f"unexpected Lean output {line[:260]}")
            pending.remove(match[1])
    if pending or count != 1:
        raise review.Rejected(f"incomplete proof log, missing {sorted(pending)}")


def check(source, state=False, initial=None, case=None, alternative=None, packed=False):
    raw = review.load_file(Path(source), 65536)
    if (case is None) != (alternative is None):
        raise review.Rejected("supply both --case and --alternative")
    witness = case is not None
    env = os.environ.copy()
    for name, value in (("CW_INITIAL", initial), ("CW_CONTEXT", case),
                        ("CW_ALTERNATIVE", alternative)):
        env.pop(name, None)
        if value is not None:
            if len(value) > 4096 or not re.fullmatch(r"(?:-?[0-9]{1,10}(?:,-?[0-9]{1,10})*)?", value):
                raise review.Rejected("expected comma-separated integers")
            env[name] = value
    with tempfile.TemporaryDirectory() as work:
        snapshot = Path(work) / "subject"
        snapshot.write_bytes(raw)
        env["CW_SOURCE"] = str(snapshot.resolve())
        result = subprocess.run(["lake", "env", "lean", "--tstack=65536", "-j1", "--stdin"],
                                cwd=review.ROOT, env=env, input=proof(state, witness, packed),
                                capture_output=True, timeout=420)
    log = (result.stdout + result.stderr).decode("utf-8", "replace")
    if result.returncode:
        raise review.Rejected(log[:2400])
    evidence(log, len(raw), witness)
    report = dict(sha256=sha256(raw).hexdigest(), bytes=len(raw),
                  scope=("packed " if packed else "") + ("outputs and next state" if state else "outputs"),
                  theorem="ReviewContract.alternatives" if witness else "ReviewContract.determined",
                  initial=initial if initial is not None else "offset zero, inputs nearest zero")
    if witness:
        report.update(case=case, alternative=alternative)
    return report


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path)
    parser.add_argument("--state", action="store_true", help="include all next-state cells")
    parser.add_argument("--packed", action="store_true", help="compare every stored scalar, including inactive payloads")
    parser.add_argument("--initial", help="admissible input values, with leading offset only for a clocked task")
    parser.add_argument("--case", help="offset if clocked, then all inputs and old state")
    parser.add_argument("--alternative", help="all outputs, then all next-state values")
    parser.add_argument("--json", action="store_true")
    args = parser.parse_args()
    try:
        prepare()
        report = check(args.source, args.state, args.initial, args.case, args.alternative, args.packed)
    except (OSError, review.Rejected, subprocess.TimeoutExpired) as e:
        sys.exit(f"NOT VERIFIED\n{e}")
    if args.json:
        print(json.dumps(report, indent=2))
    else:
        print("Lean checked", report["theorem"], "for", report["scope"])
        if args.case is not None:
            print("The alternative is permitted for the supplied case and differs from the program.")
        else:
            print("All permitted assignments agree on the requested values.")
        print("One successful source reaction. Reachability, timing and physical safety require separate checks.")
        print(report["sha256"])


if __name__ == "__main__":
    main()
