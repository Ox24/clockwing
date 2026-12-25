"""Reproduce the two data histories and the shared-processor boundary.

Use a trusted Clockwing build. Optional proofs check Lean text from that
compiler and the local Trend.lean.inc. Never execute a proof from a download
you have not reviewed. All inputs are local and every timestamp is synthetic.
"""
from argparse import ArgumentParser
from collections import Counter
import csv
from pathlib import Path
import subprocess as sp
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
SOURCES = {"observe": "Acquire", "difference": "Delta", "classify": "Trend"}


def require(ok, message):
    if not ok:
        raise ValueError(message)


def run(*cmd, cwd=HERE, expect=None, data=None):
    p = sp.run(cmd, input=data, capture_output=True, timeout=1800, cwd=cwd)
    out = p.stdout.decode("utf-8").replace("\r", "")
    log = (p.stdout + p.stderr).decode("utf-8", "replace")
    good = p.returncode == 0 if expect is None else p.returncode != 0 and expect in log
    require(good, f"{cmd} in {cwd}\n{log[-1800:]}")
    return out


def sample(cli):
    for name in ("difference", "classify"):
        run(cli, "test", name+".cw", name+".cwt")
    counts = Counter()
    with TemporaryDirectory() as work:
        for older in range(256):
            trace = Path(work)/"input.trace"
            trace.write_bytes(f"15\n{older}\n15\n128\n15\n15\n".encode())
            if older in (0, 255):
                file = "first.trace" if older == 0 else "second.trace"
                require(trace.read_bytes() == (HERE/file).read_bytes(), file)
            output = run(cli, "route", "trend.route", "--lineage", trace)
            jobs = list(csv.DictReader(output.splitlines()))
            require(all(r["status"] == "Ok" for r in jobs), f"unexpected fault at {older}")
            mid = [r for r in jobs if r["node"] == "difference"]
            require([int(r["origin"]) for r in mid] == [0, 1, 3, 4], "wrong generation")
            require(int(mid[2]["output"]) == 128 - older, "wrong difference")
            result = jobs[-1]
            expected = 3 if older < 116 else 2 if older > 140 else 1
            require((result["node"], result["job"], result["origin"], result["actual_age_us"],
                     int(result["output"])) == ("classify", "2", "3", "978", expected), result)
            require((result["oldest_input"], result["newest_input"], result["handoff_us"],
                     result["oldest_age_us"], result["newest_age_us"]) ==
                    ("1", "3", "2515", "1978", "978"), result)
            counts[expected] += 1
    require(counts == {1: 25, 2: 115, 3: 116}, counts)
    print("All 256 histories agree. 116 rising, 25 stable, 115 falling.", flush=True)
    lost = run(cli, "route", "trend.route", "--lineage", "lost.trace")
    lineage = {(r["node"],r["job"]): (r["oldest_input"],r["newest_input"])
               for r in csv.DictReader(lost.splitlines())}
    require(lineage["difference","4"] == ("-","-") and lineage["classify","3"] == ("-","-")
            and lineage["difference","5"] == ("7","7") and lineage["classify","4"] == ("7","7"),
            lineage)
    by_job = {(r["node"], r["job"]): (r["status"], r["output"])
              for r in csv.DictReader(lost.splitlines())}
    require(by_job["difference", "4"] == ("Sequence", "0") and
            by_job["classify", "3"] == ("Invalid", "0") and
            by_job["difference", "5"] == ("Ok", "19") and
            by_job["classify", "4"] == ("Ok", "3"), by_job)
    print("Loss, fallback and restart agree.")


def change(folder, file, before, after):
    path = folder / file
    data = path.read_bytes()
    require(data.count(before) == 1, f"missing unique anchor in {file}")
    path.write_bytes(data.replace(before, after))


def boundary(cli, root):
    route = run(cli, "route", "trend.route", cwd=root)
    require("978 / 978 us" in route and "1978 us" in route, route)
    change(root, "trend.route", b"1978", b"1977")
    run(cli, "route", "trend.route", cwd=root, expect="1978 us exceeds 1977 us")
    change(root, "trend.route", b"1977", b"1978")
    change(root, "classify.cw", b"978us", b"977us")
    run(cli, "check", "classify.cw", "classify.host", cwd=root)
    run(cli, "route", "trend.route", cwd=root, expect="978 us exceeds 977 us")
    change(root, "classify.cw", b"977us", b"978us")
    change(root, "trend.route", b"116", b"117")
    run(cli, "route", "trend.route", cwd=root, expect="AMBIGUOUS")
    change(root, "trend.route", b"117", b"116")
    print("Tighter freshness, shorter history and longer delays all refused.")
    run(cli, "system", "shared.cws", cwd=root)
    change(root, "classify.host", b"phase 410", b"phase 417")
    change(root, "shared.cws", b"1500", b"1888")
    report = run(cli, "system", "shared.cws", cwd=root)
    require("separation from task 1: 0 ns" in report, report)
    change(root, "shared.cws", b"1888", b"1889")
    run(cli, "system", "shared.cws", cwd=root, expect="margin -1 ns")
    change(root, "shared.cws", b"1889", b"1888")
    change(root, "shared.cws", b"196608", b"196607")
    run(cli, "system", "shared.cws", cwd=root, expect="only 196607")
    print("Adjacent reservations pass. One extra nanosecond or one missing byte fails.")


def assemble(cli, folder):
    # Reuse the common definitions once. Scope each emitted library with a
    # different namespace, verify its exact input and keep its proof intact.
    base = None
    libraries = []
    for stem, label in SOURCES.items():
        name = stem + ".cw"
        proof = run(cli, "verify", name, "--lean", cwd=folder)
        head, body = proof.split("namespace LibraryProof\n")
        require(base is None or base == head, "different library semantics")
        require(body.count("end LibraryProof") == 1, "unexpected library wrapper")
        base = head
        body = body.replace("end LibraryProof", "end " + label)
        raw = list((folder / name).read_bytes())
        libraries.append(f"namespace {label}\n{body}\nexample : {label}.source = {raw} := by decide +kernel")
    route = run(cli, "route", "trend.route", "--lean", cwd=folder)
    require(route.count("import Std") == 1, "unexpected prelude")
    spec = (HERE / "Trend.lean.inc").read_text(encoding="utf-8")
    return "\n\n".join([base, *libraries, route.replace("import Std", ""), spec]).encode()


def proof(cli, root):
    code = assemble(cli, HERE)
    p = run("lean", "--tstack=65536", "-j1", "--stdin", data=code)
    require("sorryAx" not in p and "error:" not in p, p[-1500:])
    for name in ("acquire_spec", "difference_spec", "trend_spec", "actual_route",
                 "age", "recorded", "realization", "sensitive"):
        require(f"'SamplePath.{name}' depends on axioms: [propext, Classical.choice, Quot.sound]"
                in p, name)
    print("Lean checked the three source functions, arrival assumptions, ages and sensitivity.", flush=True)
    # A weaker self-check would accept a changed specification and implementation.
    path = root/"classify.cw"
    path.write_bytes(path.read_bytes().replace(b"12", b"11"))
    run(cli, "verify", path)
    negative = run(cli, "verify", path, "--lean")
    spec = (HERE / "Trend.lean.inc").read_text(encoding="utf-8")
    reject = (HERE / "Trend.reject.lean.inc").read_text(encoding="utf-8")
    shared, _ = spec.split("-- End of shared specification.")
    witness = f"example : LibraryProof.source = {list(path.read_bytes())} := by decide +kernel"
    code = "\n".join([negative, witness, shared, reject]).encode()
    report = run("lean", "--tstack=65536", "-j1", "--stdin", data=code)
    require("sorryAx" not in report and
            "'SamplePath.different_threshold' depends on axioms: [propext, Classical.choice, Quot.sound]"
            in report, report[-1200:])
    print("Lean proved that a changed threshold passes its own contract and violates the original one.")


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--cli", default="clockwing", help="trusted executable on PATH or absolute path")
    parser.add_argument("--proof", action="store_true", help="requires Lean 4.19 and Z3")
    args = parser.parse_args()
    cli = str(Path(args.cli).resolve()) if Path(args.cli).is_file() else args.cli
    sample(cli)
    with TemporaryDirectory() as work:
        folder = Path(work)
        def reset():
            for path in HERE.iterdir():
                if path.suffix in (".cw", ".host", ".route", ".cws"):
                    (folder/path.name).write_bytes(path.read_bytes())
        reset()
        boundary(cli, folder)
        if args.proof:
            reset()
            proof(cli, folder)


if __name__ == "__main__":
    main()
