"""Recheck a grouped assignment with the fixed Lean reader.

Input files and proposals are data. Never load a compiler, solver, submitted
Lean program or external compiled module. Supply the original files in order.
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
import tomllib

import review
import review_library

ROOT = review.ROOT
VERSION = tomllib.loads((ROOT / "Cargo.toml").read_text(encoding="utf-8"))["package"]["version"]
HEADER = "document\tmember\tfunction\toperations\tcells\tcheck\tdonor\ttokens\tcount"
ERR = review.Rejected


def prepare():
    run = subprocess.run(["lake", "build", "ReviewInput", "GroupReview", "Intervals"],
                         cwd=ROOT, capture_output=True, timeout=1200)
    if run.returncode:
        raise ERR((run.stdout + run.stderr).decode("utf-8", "replace")[-2000:])


def number(text, hi):
    if not re.fullmatch(r"0|[1-9][0-9]{0,4}", text) or int(text) > hi:
        raise ERR("out-of-range plan field")
    return int(text)


def plan(raw, count):
    if not 2 <= count <= 8:
        raise ERR("expected 2 to 8 documents")
    try:
        text = raw.decode("ascii").replace("\r\n", "\n").removesuffix("\n")
    except UnicodeError as e:
        raise ERR("expected an ASCII plan") from e
    lines = text.split("\n")
    if len(lines) < 2 or lines[1] != HEADER:
        raise ERR("missing plan header")
    parts = lines[0].split("\t")
    if (len(parts) != 5 or parts[:3] != ["clockwing-plan", "1", VERSION]
            or parts[3] not in ("reuse","fresh") or parts[4] != str(count)):
        raise ERR("wrong plan version, checker, mode or document count")
    docs = [dict(donor=0, tokens=0, count=0, rows=[], files=[], initial=[]) for _ in range(count)]
    sizes = [0]*count
    expected = []
    previous = 1
    for line in lines[2:]:
        fields = line.split("\t")
        if len(fields) != 9:
            raise ERR("expected nine fields per member")
        d = number(fields[0], count)
        k = number(fields[1], 127)
        if d < previous or not d or k != sizes[d-1]:
            raise ERR("missing, repeated or out-of-order member")
        previous = d
        sizes[d-1] += 1
        name, label = fields[2], fields[5]
        if not re.fullmatch(review_library.NAME, name) or label not in ("reuse","fresh","entry"):
            raise ERR("invalid member name or decision")
        expected.append((d,k,name,number(fields[3],256),number(fields[4],16),label))
        donor, tokens, length = number(fields[6],count), number(fields[7],16384), number(fields[8],128)
        if label == "reuse":
            if parts[3] == "fresh" or not 1 <= donor < d or not tokens or k >= length:
                raise ERR("a transfer needs an earlier donor and a complete declaration")
            doc = docs[d-1]
            edge = dict(donor=donor-1,tokens=tokens,count=length)
            if doc["rows"] and any(doc[key]!=value for key,value in edge.items()):
                raise ERR("inconsistent donor or prefix")
            doc.update(edge)
            doc["rows"].append(k)
        elif donor or tokens or length:
            raise ERR("non-transferred member references a donor")
    if min(sizes) == 0:
        raise ERR("the plan must describe every document")
    return docs, expected


def evidence(log, expected, count):
    missing = {"parsed","assigned","prepared","listed","safe","verified"}
    remaining = sum(x[-1] != "reuse" for x in expected)
    members = []
    checked = False
    for raw in log.splitlines():
        line = raw.strip()
        if not line:
            continue
        m = re.fullmatch(r"Member (\d) (\d{1,3}) (\d{1,250}) (\d{1,3}) (\d{1,2}) (reuse|fresh|entry)\.", line)
        if m and not checked:
            members.append((int(m[1]), int(m[2]), review_library.units_name(int(m[3])),
                            int(m[4]),int(m[5]),m[6]))
            continue
        if not checked and line == f"Checking {remaining} new members in {count} documents.":
            checked = True
            continue
        item = re.fullmatch(r"'ReviewGroup\.(\w+)' (?:does not depend on any axioms|depends on axioms: \[(.*)\])",line)
        if (not checked or not item or item[1] not in missing or
                (item[2] is not None and set(item[2].split(", ")) - review.AXIOMS)):
            raise ERR("unexpected Lean output "+line[:240])
        missing.remove(item[1])
    if missing or members != expected:
        raise ERR("incomplete proof or the plan disagrees with the source")
    return remaining


def freeze(path, work, extra, env):
    dest = work/path
    dest.write_bytes(extra)
    env[path] = str(dest.resolve())


def check(paths, raw_plan, initial=()):
    docs, expected = plan(raw_plan, len(paths))
    given = [[] for _ in paths]
    for arg in initial:
        n, colon, item = arg.partition(":")
        if not colon or not 1 <= number(n,len(paths)) <= len(paths):
            raise ERR("expected --initial DOCUMENT:NAME=VALUES")
        given[int(n)-1].append(item)
    inputs = []
    env = {k:v for k,v in os.environ.items() if not k.startswith("CW_")}
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        for i,path in enumerate(paths):
            source, extra = review.load_source(Path(path))
            values = review_library.initial_values(given[i])
            docs[i]["initial"] = [[key,[int(x) for x in row.split(",")] if row else []]
                                  for key,row in values.items()]
            freeze(f"CW_SOURCE_{i}",work,source,env)
            if extra:
                freeze(f"CW_MANIFEST_{i}",work,extra["manifest"],env)
                names = docs[i]["files"] = [s for s in extra if s != "manifest"]
                for j,name in enumerate(names):
                    freeze(f"CW_UNIT_{i}_{j}",work,extra[name],env)
            inputs.append(dict(source=sha256(source).hexdigest(),
                               files={k:sha256(data).hexdigest() for k,data in extra.items()}))
        freeze("CW_GROUP",work,json.dumps(docs,separators=(",",":")).encode(),env)
        script = (ROOT / "tools/ReviewGroup.lean").read_bytes()
        run = review.run_lean(env,source=script,timeout=2400)
    log = (run.stdout + run.stderr).decode("utf-8","replace")
    if run.returncode:
        reason = next((line for line in log.splitlines() if "error:" in line),log[:440])
        if "Prepared" in log:
            reason += "\nSupply --initial document:name=value,... if the zero-nearest input is inadmissible."
        raise ERR(reason[:800])
    fresh = evidence(log,expected,len(paths))
    return dict(checker=VERSION, documents=inputs, plan=sha256(raw_plan).hexdigest(),
                fresh=fresh, reused=len(expected)-fresh, total=len(expected),
                theorem="ReviewGroup.verified")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("plan",type=Path)
    parser.add_argument("sources",nargs="+",type=Path)
    parser.add_argument("--initial",action="append",default=[],metavar="DOCUMENT:NAME=VALUES")
    parser.add_argument("--json",action="store_true")
    args = parser.parse_args()
    try:
        raw = review.load_file(args.plan,262144)
        plan(raw,len(args.sources))
        prepare()
        report = check(args.sources,raw,args.initial)
    except (ERR, OSError, subprocess.SubprocessError) as e:
        print("Rejected:",e,file=sys.stderr)
        return 1
    if args.json:
        print(json.dumps(report,indent=2))
    else:
        print(f"ReviewGroup.verified · {report['total']} definitions · {report['fresh']} fresh · "
              f"{report['reused']} reused · each source checked. Verify deployments separately.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
