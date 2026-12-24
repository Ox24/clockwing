"""Independently review all controllers with the fixed Lean proof script.

This experiment consumes the three files for each controller. It does not
read compiler certificates, process logs, or generated timing formulas.
"""
from argparse import ArgumentParser
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "tools"))
import review

RESULT = ROOT / "research/results/origins.json"
GROUPS = ("examples","networks","timed","devices","blocks")


def files(kit):
    for group in GROUPS:
        base = ROOT / group
        dest = ROOT if group == "examples" else base
        dest = dest/"generated" if kit else ROOT/"dist"/dest.relative_to(ROOT)
        for source in sorted(base.glob("*.cw")):
            host = source.with_suffix(".host")
            if not host.is_file():
                host = ROOT / "profiles" / ("pac.host" if source.stem == "diverter" else "local.host")
            yield source,host,dest/source.stem/"direct.wasm"


def run(kit,selected):
    review.prepare()
    records = {}
    for src,host,file in files(kit):
        if selected and src.stem not in selected:
            continue
        result=review.review(src,host,file)
        result["host"] = host.relative_to(ROOT).as_posix()
        key = src.relative_to(ROOT).as_posix()
        records[key] = result
        print(key, result["opcodes"], flush=True)
    if selected and set(selected) != {Path(k).stem for k in records}:
        raise ValueError("unknown controller")
    return records


def main():
    parser = ArgumentParser()
    parser.add_argument("--kit",action="store_true")
    parser.add_argument("--check",action="store_true")
    parser.add_argument("--only",nargs="+",help="subset of controller names, requires --check")
    args = parser.parse_args()
    if args.only and not args.check:
        parser.error("--only requires --check")
    data=run(args.kit,args.only)
    if args.check:
        ref=json.loads(RESULT.read_bytes())
        if args.only:
            ref={k:v for k,v in ref.items() if Path(k).stem in args.only}
        if data != ref:
            raise RuntimeError("verified bytes or guest limits differ from the record")
    else:
        RESULT.write_bytes((json.dumps(data,indent=2,sort_keys=True)+"\n").encode())
    print(len(data),"controller, profile and file triples checked by Lean")


if __name__=="__main__":
    main()
