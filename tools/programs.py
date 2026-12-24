"""Build, replay and independently check the structured program suite."""
import argparse
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
EXE = ".exe" if os.name == "nt" else ""
HOST = Path("profiles/local.host")
FILES = ("program.rs", "direct.wasm", "portable.wasm", "Origin.lean", "listing.txt",
         "obligations.smt2", "report.txt")


def cases():
    examples = json.loads((ROOT / "programs/examples.json").read_bytes())
    assert set(examples) == {p.stem for p in (ROOT / "programs").glob("*.cw")}
    assert set(examples) == {p.stem for p in (ROOT / "programs").glob("*.cwt")}
    return examples


def asset():
    programs = cases()
    for name, item in programs.items():
        item["source"] = (ROOT / "programs" / f"{name}.cw").read_text(encoding="utf-8")
        item["tests"] = (ROOT / "programs" / f"{name}.cwt").read_text(encoding="utf-8")
        script = ROOT / "programs" / f"{name}.cwr"
        if script.is_file():
            item["script"] = script.read_bytes().decode("utf-8")
    demo = ROOT / "projects/mailbox"
    mailbox = {
        "name": "Message queue",
        "about": "Share a bounded queue across two deployments. Each test starts empty.",
        "files": {p.name: p.read_bytes().decode() for p in sorted(demo.glob("*.cw"))},
        "manifests": {p.stem: p.read_bytes().decode() for p in sorted(demo.glob("*.cwp"))},
        "tests": (demo / "cases.cwt").read_text(encoding="utf-8"),
        "calls": ["mailbox(Action.Send, 95)", "mailbox(Action.Take, 0)", "mailbox(Action.Take, 0)"],
        "results": ["Reply { status: Outcome.Stored, data: none, size: 1 }",
                    "Reply { status: Outcome.Received, data: some(95), size: 0 }",
                    "Reply { status: Outcome.Empty, data: none, size: 0 }"]
    }
    events = {name:(ROOT/"events"/name).read_bytes().decode("utf-8")
              for name in ("streams.cws","events.host","arrivals.txt")}
    bundle = {"programs": programs, "mailbox": mailbox, "events":events,
              "host": (ROOT / HOST).read_text(encoding="utf-8")}
    return ("window.ClockwingPrograms=" + json.dumps(bundle) + ";\n").encode()


def run(*cmd):
    p = subprocess.run([str(x) for x in cmd], stdout=subprocess.PIPE, check=True, timeout=1200)
    return p.stdout


def native(folder, target, arm=False, portable=True):
    """The native reference is optional. The direct compiler does not call rustc."""
    options = ["rustc", "--edition=2021", "-Copt-level=s", "-Coverflow-checks=yes", "-Cpanic=abort",
               f"--remap-path-prefix={ROOT}=."]
    source = folder / "program.rs"
    if portable:
        run(*options, "--target", "wasm32-unknown-unknown", "--crate-type=cdylib", "-Cstrip=symbols",
            "-Clink-arg=--max-memory=131072", "-Clink-arg=-zstack-size=65536",
            source, "-o", target / "portable.wasm")
    rlib = target / "libgenerated.rlib"
    run(*options, "--crate-name=generated", "--crate-type=rlib", source, "-o", rlib)
    if arm:
        run(*options, "--target", "thumbv7em-none-eabihf", "--crate-name=generated",
            "--crate-type=rlib", source, "-o", target / "libgenerated-arm.rlib")
    runner = target / ("runner" + EXE)
    run(*options, "tools/runner.rs", "--extern", f"generated={rlib}", "-o", runner)
    return runner


def extension(cli):
    """Wrap a proof generated here with a fixed, reviewed source theorem."""
    base = run(cli,"verify","programs/channel.cw","--lean").replace(b"\r\n",b"\n")
    proof = base + b"\n" + Path("programs/Channel.lean.inc").read_bytes()
    check = subprocess.run(["lean","--tstack=65536","-j1","--stdin"],input=proof,
                           stdout=subprocess.PIPE,timeout=900)
    log = check.stdout
    if check.returncode or b"sorry" in log or b"warning:" in log or b"error:" in log:
        raise RuntimeError(log.decode("utf-8","replace")[-2000:])
    for line in log.splitlines():
        if b"depends on axioms: [" in line:
            axioms = set(line.split(b"depends on axioms: [")[1].removesuffix(b"]").split(b", "))
            assert axioms <= {b"propext",b"Classical.choice",b"Quot.sound"}, line
    for theorem in ("LibraryProof.verified","Channel.quotient","Channel.channel","Channel.exact_source"):
        assert f"'{theorem}'".encode() in log
    print("Lean checked the signed quotient and indexed selection for all legal inputs.",flush=True)


def generate(cli, out, verify=False, arm=False, kit=False, full=False):
    for name, spec in cases().items():
        src = Path("programs") / (name + ".cw")
        print("Checking", src, flush=True)
        actual = run(cli, "eval", src, *spec["calls"]).decode("utf-8").splitlines()
        assert actual == spec["results"], (name, spec["results"], actual)
        run(cli, "check", src)
        assert b"functional calls only" in run(cli, "test", src, src.with_suffix(".cwt"))
        if verify and (full or spec.get("library") or name == "filter"):
            assert b"LibraryProof.verified" in run(cli, "verify", src)
        if spec.get("library"):
            continue
        base = out / name
        if not kit:
            base.mkdir(parents=True, exist_ok=True)

        def artifact(file, mode, *args):
            data = run(cli, mode, src, *args)
            if not file.endswith(".wasm"):
                data = data.replace(b"\r\n", b"\n")
            if kit:
                assert data == (base / file).read_bytes(), (base, file)
            else:
                (base / file).write_bytes(data)

        artifact("program.rs", "build", HOST)
        artifact("direct.wasm", "wasm", HOST)
        artifact("listing.txt", "ir")
        artifact("obligations.smt2", "smt")
        artifact("report.txt", "check", HOST)
        artifact("Origin.lean", "attest", HOST, base / "direct.wasm", "--lean")
        if not kit:
            native(base, base, arm)
        if verify:
            proof = run("z3", "-T:20", base / "obligations.smt2")
            assert proof.split() == [b"sat", b"unsat"], (src, proof)
            extra = ["--example", spec["example"]] if "example" in spec else []
            checked = run(sys.executable, "tools/review.py", src, HOST, base / "direct.wasm", *extra)
            assert b"Lean checked the source" in checked
            if full or name == "stream":
                check = run(cli, "attest", src, HOST, base / "direct.wasm", "--check", base / "Origin.lean")
                assert b"Origin.from_source" in check
            print("  Source, feasibility, behavior, memory, host and guest checked", flush=True)
    if verify:
        extension(cli)
        with tempfile.TemporaryDirectory() as work:
            for src in ("frames", "packets", "filter"):
                folder = Path(work) / src
                if full:
                    run(cli, "verify", f"programs/{src}.cw", HOST, "--emit", folder)
                    for left, right in [("Origin.lean", "Origin.lean"), ("program.wasm", "direct.wasm")]:
                        assert (folder / left).read_bytes() == (out / src / right).read_bytes()


if __name__ == "__main__":
    os.chdir(ROOT)
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--kit", action="store_true")
    ap.add_argument("--verify", action="store_true")
    ap.add_argument("--arm", action="store_true")
    ap.add_argument("--proof",action="store_true",help="Only check the author proof for channel.cw")
    ap.add_argument("--full", action="store_true", help="Also check every generated proof with the CLI")
    args = ap.parse_args()
    tool = ROOT / ("" if args.kit else "target/release") / ("clockwing" + EXE)
    folder = ROOT / ("programs/generated" if args.kit else "dist/programs")
    if args.proof:
        extension(tool)
    else:
        generate(tool, folder, args.verify or args.full, args.arm, args.kit, args.full)
