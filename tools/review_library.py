"""Verify every function directly from a source or a source project.

Run from a trusted checkout or native kit with the pinned Lean toolchain.
There is no compiler, external solver, guest or user proof in this path.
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

ROOT = review.ROOT
IDENT = r"[A-Za-z][A-Za-z0-9_]{0,47}"
NAME = rf"(?:{IDENT}\.)?{IDENT}(?:\[[1-9][0-9]{{0,2}}\])?"


def prepare():
    run = subprocess.run(["lake", "build", "ReviewInput", "LibraryReview", "Retention", "Invariants", "Sharing", "Intervals"],
                         cwd=ROOT, capture_output=True, timeout=900)
    if run.returncode:
        raise review.Rejected((run.stdout + run.stderr).decode("utf-8", "replace")[-2000:])


def units_name(key):
    # Decode the independent reader's base-128 name for display only.
    chars = []
    while key > 1:
        key, last = divmod(key, 128)
        chars.append(chr(last))
    name = "".join(reversed(chars))
    if key != 1 or not re.fullmatch(NAME, name):
        raise review.Rejected("invalid function key")
    return name


def initial_values(samples):
    given = {}
    for arg in samples:
        name, sep, values = arg.partition("=")
        if not sep or not re.fullmatch(NAME, name) or len(values) > 4096 or not re.fullmatch(
                r"(?:-?[0-9]{1,10}(?:,-?[0-9]{1,10})*)?", values):
            raise review.Rejected("expected --initial 'function=value,...' with signed integers")
        if name in given or len(given) >= 128:
            raise review.Rejected("give at most one initial input per function or size")
        given[name] = values
    return given


def evidence(log, size, project):
    required = {"parsed", "nonempty", "prepared", "listed", "safe", "verified", "retained", "invariants", "sharing", "slots"}
    if project:
        required.update(("linked", "project"))
    expected = None
    units = []
    for line in log.splitlines():
        if not line.strip():
            continue
        row = re.fullmatch(r"Unit ([0-9]{1,220}) ([0-9]{1,3}) ([0-9]{1,3})(?: history ([0-9]|1[0-6]))?(?: invariants ([1-9][0-9]{0,2}))?(?: reused ([1-9][0-9]{0,3}) slots ([0-9,]{1,4095}))?\.", line)
        if row and expected is None:
            name = units_name(int(row[1]))
            ops, cells = int(row[2]), int(row[3])
            if not (1 <= ops <= 256 and 0 <= cells <= 16) or any(x["name"] == name for x in units):
                raise review.Rejected("invalid definition summary")
            unit = dict(name=name, operations=ops, cells=cells)
            if row[4] is not None:
                unit["history"] = int(row[4])
            if row[5] is not None:
                count = int(row[5])
                if not cells or 2 * count + 2 * cells + 1 > ops:
                    raise review.Rejected("invalid state invariant count")
                unit["invariants"] = count
            if row[6] is not None:
                count = int(row[6])
                if ops + count > 1024:
                    raise review.Rejected("logical operation limit exceeded")
                numbers = row[7].split(",")
                if len(numbers) != ops + count or any(not re.fullmatch("0|[1-9][0-9]{0,2}", s) for s in numbers):
                    raise review.Rejected("invalid register list")
                slots = [int(s) for s in numbers]
                if list(dict.fromkeys(slots)) != list(range(ops)):
                    raise review.Rejected("invalid register order")
                unit.update(reused=count, slots=slots)
            units.append(unit)
            continue
        total = re.fullmatch(rf"Read {size} source bytes and ([1-9][0-9]{{0,2}}) units\.", line)
        if total and expected is None:
            expected = int(total[1])
            continue
        decl = re.fullmatch(r"'ReviewLibrary\.(\w+)' (?:does not depend on any axioms|depends on axioms: \[(.*)\])", line)
        if (expected is None or not decl or decl[1] not in required or
                (decl[2] is not None and set(decl[2].split(", ")) - review.AXIOMS)):
            raise review.Rejected("unexpected Lean output "+line[:240])
        required.remove(decl[1])
    if required or expected != len(units) or not 1 <= len(units) <= 128:
        raise review.Rejected(f"incomplete proof log, missing {sorted(required)}")
    return units


def check(path, samples=()):
    path = Path(path)
    raw, extra = review.load_source(path)
    given = initial_values(samples)
    script = (ROOT / "tools/ReviewLibrary.lean").read_bytes()
    if extra:
        script += b"\n" + (ROOT / "tools/ReviewLibraryProject.lean.inc").read_bytes()
    env = os.environ.copy()
    env["CW_ARG_COUNT"] = str(len(given))
    for j, (name, values) in enumerate(given.items()):
        env[f"CW_ARG_NAME_{j}"] = name
        env[f"CW_ARGS_{j}"] = values
    with tempfile.TemporaryDirectory() as work:
        source = Path(work) / "subject"
        source.write_bytes(raw)
        env["CW_SOURCE"] = str(source.resolve())
        review.freeze_project(work, extra, env)
        run = review.run_lean(env, source=script, timeout=1200)
    log = (run.stdout + run.stderr).decode("utf-8", "replace")
    if run.returncode:
        reason = next((line for line in log.splitlines() if "error:" in line), log[:440])
        if "Prepared" in log and "decide" in log:
            reason += "\nCheck initial values, argument ranges, ownership and layout. " \
                      "Supply --initial 'name=value,...' when a precondition excludes the default."
        raise review.Rejected(reason[:720])
    units = evidence(log, len(raw), bool(extra))
    if set(given) - {u["name"] for u in units}:
        raise review.Rejected("an initial input names an unknown function")
    result = dict(sha256=sha256(raw).hexdigest(), bytes=len(raw), definitions=units,
                  initial=given, default="nearest in-range value to zero for each argument field",
                  sharing_theorem="ReviewLibrary.sharing",
                  theorem="ReviewLibrary.project" if extra else "ReviewLibrary.verified")
    if extra:
        result["files"] = {name: sha256(value).hexdigest() for name, value in extra.items()}
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path, help="structured .cw library or .cwp project")
    parser.add_argument("--initial", action="append", default=[], metavar="NAME=VALUES",
                        help="example arguments by function name, in flattened declaration order")
    parser.add_argument("--json", action="store_true")
    args = parser.parse_args()
    try:
        initial_values(args.initial)
        prepare()
        report = check(args.source, args.initial)
    except (review.Rejected, OSError, subprocess.SubprocessError) as error:
        print("Library review did not establish the claim.", str(error), file=sys.stderr)
        return 1
    if args.json:
        print(json.dumps(report, indent=2))
    else:
        print("Lean checked", report["theorem"])
        for entry in report["definitions"]:
            cell = "cell" if entry["cells"] == 1 else "cells"
            clause = f' · history {entry["history"]} (ReviewLibrary.retained)' if "history" in entry else ""
            if "invariants" in entry:
                clause += f' · state invariants {entry["invariants"]} (ReviewLibrary.invariants)'
            if "reused" in entry:
                clause += f' · {entry["operations"] + entry["reused"]} requested · {entry["reused"]} reused (ReviewLibrary.sharing)'
            print(entry["name"], "·", entry["operations"], "operations ·", entry["cells"], "private", cell+clause)
        print("All definitions satisfy their contracts. Each has an admissible initial call.")
        print("This result covers functions only. It gives no timing or binary guarantee.")
        print(report["sha256"])
    return 0


if __name__ == "__main__":
    sys.exit(main())
