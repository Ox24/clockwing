"""Check a functional counterexample directly from a program and a .cwt test.

Run from a trusted checkout or native kit with the pinned Lean toolchain.
Both inputs are data. The fixed proof uses neither Clockwing nor Z3.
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
from review_library import units_name

ROOT = review.ROOT


def prepare():
    run = subprocess.run(["lake", "build", "ReviewInput", "Counterexample"],
                         cwd=ROOT, capture_output=True, timeout=900)
    if run.returncode:
        raise review.Rejected((run.stdout + run.stderr).decode("utf-8", "replace")[-2000:])


def evidence(log, source_bytes, test_bytes, project=False):
    required = {"reproduced", "refuted"}
    if project:
        required.update(("linked", "project"))
    finding = None
    for line in log.splitlines():
        if not line.strip():
            continue
        row = re.fullmatch(rf"Failure ([0-9]{{1,220}}) ([0-9]{{1,3}}) from "
                           rf"{source_bytes} source bytes and {test_bytes} test bytes\.", line)
        if row and finding is None:
            name, slot = units_name(int(row[1])), int(row[2])
            if not 0 <= slot < 256:
                raise review.Rejected("invalid instruction index")
            finding = (name, slot)
            continue
        decl = re.fullmatch(r"'ReviewCase\.(\w+)' (?:does not depend on any axioms|depends on axioms: \[(.*)\])", line)
        if (finding is None or not decl or decl[1] not in required or
                (decl[2] is not None and set(decl[2].split(", ")) - review.AXIOMS)):
            raise review.Rejected("unexpected Lean output "+line[:240])
        required.remove(decl[1])
    if finding is None or required:
        raise review.Rejected(f"incomplete proof log, missing {sorted(required)}")
    return finding


def check(source, case, expected=None):
    raw, extra = review.load_source(Path(source))
    tests = review.load_file(Path(case), 65536)
    script = (ROOT / "tools/ReviewCase.lean").read_bytes()
    if extra:
        script += b"\n" + (ROOT / "tools/ReviewCaseProject.lean.inc").read_bytes()
    with tempfile.TemporaryDirectory() as work:
        env = os.environ.copy()
        for key, data in [("CW_SOURCE", raw), ("CW_TEST", tests)]:
            path = Path(work) / key
            path.write_bytes(data)
            env[key] = str(path.resolve())
        review.freeze_project(work, extra, env)
        run = review.run_lean(env, source=script, timeout=1200)
    log = (run.stdout + run.stderr).decode("utf-8", "replace")
    if run.returncode:
        reason = next((line for line in log.splitlines() if "error:" in line), log[:440])
        raise review.Rejected(reason[:720])
    name, slot = evidence(log, len(raw), len(tests), bool(extra))
    if expected is not None and tuple(expected) != (name, str(slot)):
        raise review.Rejected(f"expected a different violation, reproduced {name} slot {slot}")
    result = dict(function=name, slot=slot, source_sha256=sha256(raw).hexdigest(),
                  test_sha256=sha256(tests).hexdigest(),
                  theorems=["ReviewCase.reproduced", "ReviewCase.refuted"])
    if extra:
        result["files"] = {name: sha256(value).hexdigest() for name, value in extra.items()}
        result["theorems"].append("ReviewCase.project")
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path, help="structured .cw library or .cwp project")
    parser.add_argument("test", type=Path, help="one test group of accept calls to one function")
    parser.add_argument("--expect", nargs=2, metavar=("FUNCTION", "SLOT"),
                        help="also require the specified function and zero-based instruction number")
    parser.add_argument("--json", action="store_true")
    args = parser.parse_args()
    try:
        prepare()
        result = check(args.source, args.test, args.expect)
    except (review.Rejected, OSError, subprocess.SubprocessError) as error:
        print("Counterexample was not established.", str(error), file=sys.stderr)
        return 1
    if args.json:
        print(json.dumps(result, indent=2))
    else:
        print("Lean checked", ", ".join(result["theorems"]))
        print(result["function"], "· first failed obligation at slot", result["slot"])
        print("The last call violates the program specification. No timing claim.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
