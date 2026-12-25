"""Recheck browser downloads after node tools/test_studio.cjs.

Use a trusted CLI and fixed reviewer. These tests never execute shell commands
from the archive or pass a downloaded proof to Lean.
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
CLI = ROOT / "target/release" / ("clockwing.exe" if os.name == "nt" else "clockwing")
FILES = {"cases.cwt", "profile.host", "README.txt", "run.cwr"}
OUTPUT = {"program.wasm", "Origin.lean", "report.txt", "listing.txt", "obligations.smt2"}
UNITS = {"units/" + n for n in ("program.cwp", "types.cw", "storage.cw", "mailbox.cw", "arrival.cw")}


def check(key, full):
    project, backup = key not in ("checked", "restart", "delay", "rolling", "pulse"), key in ("unfinished","starter")
    starter = key in ("starter","starter-proof")
    src = "units/program.cwp" if project else "program.cw"
    expected = FILES | (UNITS if project else {src})
    if key == "features":
        expected = FILES | {src, "units/main.cw","units/peak.cw","units/travel.cw"}
    if starter:
        expected = FILES | {src, "units/main.cw","units/entry.cw"}
    if not backup:
        expected |= OUTPUT | ({"linked.cw"} if project else set())
    elif not starter:
        expected |= {"units/periodic.cw", "units/periodic.cwp", "units/library.cwp"}
    archive = ROOT / ("tmp/screens/" + key + "-1440")
    with ZipFile(archive) as z, tempfile.TemporaryDirectory() as work:
        assert sorted(z.namelist()) == sorted(expected)
        assert all(i.file_size < 8 * 1024 * 1024 for i in z.infolist())
        folder = Path(work)
        for label in sorted(expected):
            target = folder / label
            target.parent.mkdir(exist_ok=True)
            target.write_bytes(z.read(label))

        def run(*cmd, error=None):
            p = subprocess.run(cmd, cwd=folder, env=review.cli_env(), capture_output=True, timeout=1800)
            if error is not None:
                assert p.returncode and error in p.stderr, (p.returncode, p.stderr[-500:])
            else:
                assert p.returncode == 0, (cmd[:3], p.stdout[-500:], p.stderr[-900:])
            return p.stdout

        if starter:
            run(CLI,"new","local project")
            template = folder / "local project"
            for name, copy in [("main.cw","units/main.cw"),("entry.cw","units/entry.cw"),
                    ("app.cwp",src),("main.cwt","cases.cwt"),("example.host","profile.host"),
                    ("calls.cwr","run.cwr")]:
                generated = (template/name).read_bytes()
                if name == "entry.cw":
                    generated = generated.replace(b"100us",b"70us")
                assert generated == z.read(copy), (key, name)
            assert b"5 checks" in run(CLI,"test",src,"cases.cwt")
            assert b"70 us / 70 us" in run(CLI,"check",src,"profile.host")
            if backup:
                print("Edited starter project matches the CLI template with just the deadline change.",flush=True)
                return
        if backup:
            assert b"missing[i]" in z.read("units/storage.cw")
            run(CLI, "check", src, error=b"storage.cw:")
            print("Unfinished project saved including both inactive manifests.", flush=True)
            return
        if project:
            if key == "features":
                for name in ("main.cw", "peak.cw", "travel.cw"):
                    assert z.read("units/" + name) == (ROOT / "projects/features" / name).read_bytes()
                assert b"196 us / 200 us" in z.read("report.txt")
                assert b"10 checks" in run(CLI,"test",src,"cases.cwt")
            elif not starter:
                assert b"sporadic 900us" in z.read("units/arrival.cw")
            run(CLI, "link", src, "independent.cw")
            assert (folder / "independent.cw").read_bytes() == z.read("linked.cw")
        elif key in ("delay","restart","rolling","pulse"):
            example = ROOT / "projects" / key
            assert z.read(src) == (example/(key+".cw")).read_bytes()
            assert z.read("cases.cwt").rstrip() == (example/(key+".cwt")).read_bytes().rstrip()
            expected = {"delay": b"76 us / 150 us", "restart": b"222 us / 250 us",
                        "rolling": b"126 us / 126 us","pulse": b"146 us / 146 us"}[key]
            assert expected in z.read("report.txt")
        else:
            assert b"deadline 94us" in z.read(src)
            assert b"jitter 9" in z.read("profile.host")
            assert b"93 us / 94 us" in z.read("report.txt")
            assert b"test repeated" in z.read("cases.cwt")
        for mode, name, args in [("ir", "listing.txt", []), ("smt", "obligations.smt2", []),
                                ("check", "report.txt", ["profile.host"])]:
            expected_text = run(CLI, mode, src, *args).replace(b"\r\n", b"\n").rstrip()
            assert z.read(name).rstrip() == expected_text, (key, name)
        assert run(CLI, "wasm", src, "profile.host") == z.read("program.wasm")
        assert b"functional calls only" in run(CLI, "test", src, "cases.cwt")
        replay = run(CLI, "simulate", src, "profile.host", "run.cwr")
        needle = {"pulse": b"energy: 131072, peak: 32768","rolling": b"Sequence (fallback, state reset)", "delay": b"Ok \xc2\xb7 27", "restart": b"Late (fallback, state reset)",
                  "features": b"travel: 510"}.get(key)
        assert (needle or (b"65535" if starter else b"some(95)" if project else b"Ok \xc2\xb7 -2")) in replay
        attest = (CLI, "attest", src, "profile.host", "program.wasm")
        script = run(*attest, "--lean").replace(b"\r\n", b"\n")
        assert z.read("Origin.lean") == script
        check_proof = (*attest, "--check", "Origin.lean")
        (folder/"Origin.lean").write_bytes(script+b"\n")
        run(*check_proof, error=b"certificate differs")
        (folder/"Origin.lean").write_bytes(script)
        (folder/src).write_bytes(z.read(src)+b"\n")
        run(*check_proof, error=b"certificate differs")
        (folder/src).write_bytes(z.read(src))
        print(key, "Guest, proof text, report, instructions, solver input, tests and calls match. Edits refused.", flush=True)
        if full:
            assert b"LibraryProof.verified" in run(CLI, "verify", src)
            reviewed = run(sys.executable, ROOT/"tools/review_library.py", src)
            assert b"Lean checked ReviewLibrary." in reviewed
            assert b"tools/review_library.py "+src.encode() in z.read("README.txt")
            print(key, "Definitions proved and independently reviewed.", flush=True)
            if starter:
                assert b"Determinacy.determined" in run(CLI, "contract", src, "--require-unique")
                print(key, "Entry result determined.", flush=True)
            assert b"Origin.from_source" in run(*check_proof)
            print(key, "Regenerated proof checked.", flush=True)
            reviewed = run(sys.executable, ROOT/"tools/review.py", src, "profile.host", "program.wasm")
            assert b"Lean checked the source" in reviewed
            print(key, "Independent Lean review passed.", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--full", action="store_true")
    args = parser.parse_args()
    for kind in ("starter", "starter-proof", "unfinished", "checked", "project", "features", "delay", "restart", "rolling", "pulse"):
        check(kind, args.full)
