"""Reproduce the two browser archives from original inputs, including the edited trace."""
import argparse
from pathlib import Path
import os
import subprocess
import tempfile
from zipfile import ZipFile

import review

ROOT = review.ROOT
CLI = ROOT / "target/release" / ("clockwing.exe" if os.name == "nt" else "clockwing")
PROJECT = ROOT / "projects/trend"


def require(ok, message):
    if not ok:
        raise RuntimeError(message)


def check(kind, full):
    names = ("observe", "difference", "classify")
    cases = ("first", "second", "lost")
    originals = {"trend.route", *(n+ext for n in names for ext in (".cw", ".host")),
                 *(case+".trace" for case in cases)}
    proof = "generated/Route.lean"
    report = "generated/report.txt"
    outputs = {proof, report, *("generated/"+case+".csv" for case in cases)}
    allowed = originals | outputs | {"README.txt"}
    with ZipFile(ROOT / f"tmp/screens/history-{kind}-1440") as z, tempfile.TemporaryDirectory() as work:
        folder = Path(work)
        require(sorted(z.namelist()) == sorted(allowed), z.namelist())
        require(all(f.file_size <= 1024*1024 for f in z.infolist()), "oversized item")
        for name in sorted(allowed):
            data = z.read(name)
            if name in originals:
                expected = (PROJECT / name).read_bytes()
                if kind == "edited" and name == "second.trace":
                    expected = expected.replace(b"\n255\n", b"\n140\n")
                require(data == expected, name)
            path = folder / name
            path.parent.mkdir(exist_ok=True)
            path.write_bytes(data)
        readme = z.read("README.txt")
        for name in names:
            require(("clockwing verify trial/"+name+".cw").encode() in readme, name)
        require(b"clockwing route trial/trend.route --check trial/generated/Route.lean" in readme, readme)

        def run(*cmd, error=None):
            p = subprocess.run([CLI, *cmd], cwd=folder, env=review.cli_env(),
                               capture_output=True, timeout=1800)
            if error is not None:
                require(p.returncode == 1 and error in p.stderr, (p.returncode, p.stderr[-500:]))
            else:
                require(p.returncode == 0, (cmd, p.stdout[-500:], p.stderr[-900:]))
            return p.stdout.replace(b"\r\n", b"\n")

        args = ["route", "trend.route"]
        require(run(*args).rstrip() == z.read(report).rstrip(), "changed report")
        require(run(*args, "--lean") == z.read(proof), "changed certificate")
        for name in cases:
            data = run(*args, "--lineage", name+".trace")
            require(data.rstrip() == z.read("generated/"+name+".csv").rstrip(), name)
            if name == "second":
                expected = b"1" if kind == "edited" else b"2"
                require(data.splitlines()[-1].split(b",")[9] == expected, "wrong final result")
        (folder/proof).write_bytes(z.read(proof)+b"\n")
        run(*args, "--check", proof, error=b"certificate differs")
        (folder/proof).write_bytes(z.read(proof))
        original = z.read("trend.route")
        (folder/"trend.route").write_bytes(original.replace(b"1978", b"1977"))
        run(*args, "--check", proof, error=b"1978 us exceeds 1977 us")
        (folder/"trend.route").write_bytes(original.replace(b"20 116", b"21 116"))
        run(*args, "--check", proof, error=b"certificate differs")
        (folder/"trend.route").write_bytes(original)
        (folder/"difference.cw").write_bytes(z.read("difference.cw").replace(b"history 1", b"history 0"))
        run(*args, "--check", proof, error=b"cannot establish history 0")
        (folder/"difference.cw").write_bytes(z.read("difference.cw"))
        print(kind, "source, route and all traces match. Invalid clauses and changed proofs refused.", flush=True)
        if full and kind == "default":
            # The edited bundle has the same proof inputs. The change is to a diagnostic trace only.
            for name in names:
                require(b"LibraryProof.retained" in run("verify", name+".cw"), name)
            require(b"age bounds for all integer releases checked" in run(*args, "--check", proof),
                    "missing route result")
            print("Lean checked the source declarations and regenerated route certificate.", flush=True)
        return {key: z.read(key) for key in allowed}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--full", action="store_true")
    args = parser.parse_args()
    default = check("default", args.full)
    edited = check("edited", args.full)
    require({k for k in default if default[k] != edited[k]} == {"second.trace", "generated/second.csv"},
            "changing a trace must not change the theorem")
