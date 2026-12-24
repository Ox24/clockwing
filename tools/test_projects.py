"""Reproduce the multi-file example and check the identity of every input."""
import argparse
from hashlib import sha256
import os
from pathlib import Path
import shutil
import subprocess
from tempfile import TemporaryDirectory

import review

ROOT = review.ROOT
PROJECT = ROOT / "projects/mailbox"
HOST = ROOT / "profiles/local.host"
EXE = "clockwing.exe" if os.name == "nt" else "clockwing"


def check(cli, full):
    def run(*cmd, reject=None):
        p = subprocess.run([cli,*cmd], capture_output=True, timeout=1200)
        if reject:
            assert p.returncode and reject.encode() in p.stderr, (cmd,p.stderr[:600])
        elif p.returncode:
            raise RuntimeError((cmd,p.stdout[-1000:],p.stderr[-1200:]))
        return p.stdout

    with TemporaryDirectory() as work:
        root = Path(work)
        local = root / "example"
        shutil.copytree(PROJECT, local)
        periodic, arrival, library = [local / f"{n}.cwp" for n in ("periodic","arrival","library")]
        for project in [library, periodic, arrival]:
            dest = root / f"{project.stem}.cw"
            run("link",project,dest)
            run("link",project,dest,reject="cw")
            source, files = review.load_project(project)
            assert dest.read_bytes() == source
            assert b"14 checks" in run("test",project,local/"cases.cwt")
            assert run("check",dest) == run("check",project)
            if project != library:
                assert run("wasm",project,HOST) == run("wasm",dest,HOST)
        assert b"Outcome.Stored" in run("eval", library,"mailbox(Action.Send, 95)")
        # Destructive operations are confined to copies in this temporary directory.
        old = arrival.read_bytes()
        for bad in [b"source ../other.cw", b"source a.cw\nsource a.cw",b"source NUL.cw",
                    b"source con.cw",b"source a.cw\n"*17]:
            arrival.write_bytes(bad)
            run("check",arrival,reject="project")
            try:
                review.load_project(arrival)
            except review.Rejected:
                pass
            else:
                raise AssertionError("independent reader accepted a malformed project")
        arrival.write_bytes(old)
        storage = local / "storage.cw"
        saved = storage.read_bytes()
        storage.write_bytes(saved.replace(b"xs[i]", b"typo[i]"))
        run("check",arrival,reject="storage.cw:")
        storage.write_bytes(saved)
        banks = ROOT / "projects/banks.cw"
        assert b"3 checks" in run("test",banks,banks.with_suffix(".cwt"))
        if full:
            review.prepare()
            nested = root / "banks.wasm"
            run("wasm",banks,HOST,nested)
            assert b"Origin.from_source" in run("attest",banks,HOST,nested)
            assert review.review(banks,HOST,nested)["theorem"] == "Review.result"
            assert b"ProjectProof.verified" in run("verify",library)
            dest = root / "checked"
            assert b"ProjectProof.verified" in run("verify", arrival, HOST, "--emit", dest)
            emitted = dest / "units/project.cwp"
            assert emitted.read_bytes() == old
            guest,proof = dest/"program.wasm",dest/"Origin.lean"
            assert proof.read_bytes() == run("attest",emitted,HOST,guest,"--lean").replace(b"\r\n",b"\n")
            report = review.review(emitted, HOST, guest)
            assert report["theorem"] == "Review.project"
            for name,data in {"source":source, **files}.items():
                assert report["sha256"][name] == sha256(data).hexdigest()
            # Changing just a comment leaves the guest unchanged and must
            # nevertheless invalidate the old identity claim.
            storage.write_bytes(saved + b"\n// changed")
            assert guest.read_bytes() == run("wasm",arrival,HOST)
            run("attest",arrival,HOST,guest,"--check",proof,reject="certificate differs")
            storage.write_bytes(saved)
            arrival.write_bytes(old + b"\n# changed")
            run("attest",arrival,HOST,guest,"--check",proof,reject="certificate differs")
            arrival.write_bytes(old)
            (local/"arrival.cw").write_bytes((local/"periodic.cw").read_bytes())
            try:
                review.review(arrival, HOST, guest)
            except review.Rejected as e:
                assert "decide" in str(e) or "encoded" in str(e), e
            else:
                raise AssertionError("a different deadline retained the original guest")
            print("Checked the complete library, activation, source order, guest and independent review.")
    print("Both deployments share the same tested mailbox.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    source = parser.add_mutually_exclusive_group()
    source.add_argument("--kit",action="store_true")
    source.add_argument("--debug",action="store_true")
    parser.add_argument("--full",action="store_true")
    args = parser.parse_args()
    base = "" if args.kit else "target/debug" if args.debug else "target/release"
    check(ROOT / base / EXE,args.full)
