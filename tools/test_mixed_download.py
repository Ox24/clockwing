"""Cross-check the mixed workbench ZIPs against the native CLI and fixed reviewer."""
import argparse
import os
from pathlib import Path
import subprocess
import sys
import tempfile
from zipfile import ZipFile

import review

ROOT = review.ROOT
CLI = ROOT / "target/release" / ("clockwing.exe" if os.name == "nt" else "clockwing")


def check(negative, full):
    name = "miss" if negative else "mixed"
    manifest = "events/overload.cws" if negative else "events/mixed.cws"
    trace = "events/tie.txt" if negative else "events/mixed.txt"
    proof = "generated/Miss.lean" if negative else "generated/System.lean"
    report = "generated/miss.txt" if negative else "generated/schedule.txt"
    guests = {f"generated/task-{i}.wasm" for i in range(2 if negative else 3)}
    sources = {"programs/center.cw", "programs/stream.cw", manifest}
    if negative:
        sources |= {"events/slow.host"}
    else:
        sources |= {"programs/frames.cw", "events/events.host", "events/offset.host", "events/sporadic.host"}
    expected = sources | guests | {proof, report, trace, "README.txt"}
    if not negative:
        expected.add("timeline.txt")
    with ZipFile(ROOT / f"tmp/screens/{name}-1440") as z, tempfile.TemporaryDirectory() as work:
        assert sorted(z.namelist()) == sorted(expected)
        assert all(i.file_size < 8 * 1024 * 1024 for i in z.infolist())
        folder = Path(work)
        for label in sorted(expected):
            target = folder / label
            target.parent.mkdir(exist_ok=True)
            data = z.read(label)
            if label in sources:
                original = (ROOT / label).read_bytes()
                if label == "events/offset.host":
                    original = original.replace(b"phase 200", b"phase 55")
                assert data == original, label
            target.write_bytes(data)
        assert b"tools/review_system.py --mixed" in z.read("README.txt")

        def run(*cmd, error=None):
            p = subprocess.run(cmd, cwd=folder, env=review.cli_env(), capture_output=True, timeout=1800)
            if error is not None:
                assert p.returncode and error in p.stderr, (p.returncode, p.stderr[-500:])
            else:
                assert p.returncode == 0, (cmd[:3], p.stdout[-500:], p.stderr[-900:])
            return p.stdout

        witness = ["--witness", trace] if negative else []
        args = [CLI, "mixed", manifest, *witness]
        if negative:
            run(CLI, "mixed", manifest, error=b"inconclusive")
            assert b"at least 2 ns" in z.read(report)
            assert z.read(trace) == (ROOT / trace).read_bytes()
        else:
            assert b"[4672, 26744, 26012]" in z.read(report)
            assert run(*args, "--simulate", trace).rstrip() == z.read("timeline.txt").rstrip()
        assert run(*args).rstrip() == z.read(report).rstrip()
        run(*args, "--emit", "new")
        for label in guests | {proof, report}:
            assert (folder / "new" / Path(label).name).read_bytes() == z.read(label), label
            reason = b"certificate differs" if label == proof else b"differs from"
            (folder / label).write_bytes(z.read(label)+b"\n")
            run(*args, "--check", "generated", error=reason)
            (folder / label).write_bytes(z.read(label))
        if negative:
            (folder / trace).write_bytes(b"0 0\n0 1")
            run(*args, "--check", "generated", error=b"No guarantee follows")
            (folder / trace).write_bytes(z.read(trace))
        else:
            (folder / trace).write_bytes(b"0 2")
            run(*args, "--simulate", trace, error=b"missing periodic")
            (folder / trace).write_bytes(z.read(trace))
        print(name, "manifest, guests, report and proof agree. Edits refused.", flush=True)
        if full:
            theorem = b"refuted" if negative else b"deadlines"
            assert b"Deployment."+theorem in run(*args, "--check", "generated")
            receipt = run(sys.executable, ROOT/"tools/review_system.py","--mixed",
                          manifest, "generated", *witness)
            assert b"ReviewMixed."+theorem in receipt
            print(name, "independent Lean review passed.", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--full", action="store_true")
    options = parser.parse_args()
    for miss in (True, False):
        check(miss, options.full)
