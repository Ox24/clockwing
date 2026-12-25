"""Cross-check a changed FIFO manifest and trace exported by test_event_page.cjs.

Only known filenames are unpacked. Independent verification takes data as
input and never runs a script or command from the archive.
"""
import argparse
import os
from pathlib import Path
import subprocess
import sys
import tempfile
from zipfile import ZipFile

import review

ROOT = Path(__file__).resolve().parents[1]
CLI = ROOT / "target/release" / ("clockwing.exe" if os.name=="nt" else "clockwing")
MANIFEST = "events/streams.cws"
SOURCES = {"programs/packets.cw", "programs/stream.cw", "events/events.host"}
ARTIFACTS = {"generated/"+name for name in ("schedule.txt", "System.lean", "task-0.wasm", "task-1.wasm")}


def check(full):
    expected = SOURCES | ARTIFACTS | {MANIFEST, "README.txt", "events/arrivals.txt", "timeline.txt"}
    with ZipFile(ROOT/"tmp/screens/events-1440") as z, tempfile.TemporaryDirectory() as work:
        assert sorted(z.namelist()) == sorted(expected)
        assert all(i.file_size < 8 * 1024 * 1024 for i in z.infolist())
        folder = Path(work)
        for label in sorted(expected):
            target = folder / label
            target.parent.mkdir(exist_ok=True)
            target.write_bytes(z.read(label))
        for label in SOURCES:
            assert z.read(label) == (ROOT/label).read_bytes()
        manifest = z.read(MANIFEST)
        assert manifest == (ROOT/MANIFEST).read_bytes().replace(b"fifo 3000",b"fifo 5994")
        assert z.read("events/arrivals.txt") == b"9007199254740993 0\n9007199254740993 1"

        def run(*cmd, error=None):
            p = subprocess.run(cmd, cwd=folder, env=review.cli_env(), capture_output=True, timeout=1600)
            if error is not None:
                assert p.returncode and error in p.stderr, (p.returncode, p.stderr[-500:])
            else:
                assert p.returncode == 0, (cmd[:3], p.stdout[-500:], p.stderr[-900:])
            return p.stdout.replace(b"\r\n", b"\n")

        args = (CLI,"events",MANIFEST)
        timeline = run(*args, "--simulate","events/arrivals.txt")
        assert timeline == z.read("timeline.txt")
        assert int(timeline.splitlines()[-1].split()[4]) == 9007199254740993 + 57948
        run(*args,"--emit","rebuilt")
        for label in ARTIFACTS:
            assert (folder/"rebuilt"/Path(label).name).read_bytes() == z.read(label), label
        print("Exact manifest, stamped trace, two binary files, schedule and proof match.", flush=True)
        for label, why in [("generated/System.lean", b"certificate differs"),
                           ("generated/task-1.wasm", b"differs from the direct build"),
                           ("generated/schedule.txt", b"schedule.txt differs")]:
            (folder/label).write_bytes(z.read(label)+b"\n")
            run(*args,"--check","generated",error=why)
            (folder/label).write_bytes(z.read(label))
        (folder/MANIFEST).write_bytes(manifest.replace(b"entry 6000",b"entry 6001"))
        run(*args,error=b"deficit 1 ns")
        (folder/MANIFEST).write_bytes(manifest)
        print("Each altered file and the one-nanosecond excess were rejected.", flush=True)
        if full:
            assert b"Deployment.deadlines" in run(*args,"--check","generated")
            print("Lean checked the regenerated FIFO certificate.", flush=True)
            receipt = run(sys.executable, ROOT/"tools/review_system.py","--events",MANIFEST,
                         "generated","--example","0=0,0,1,0,0,0,0,0")
            assert b"Lean checked every guest" in receipt
            print("The independent reviewer checked every handler and the shared deadline theorem.", flush=True)


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--full",action="store_true")
    check(parser.parse_args().full)
