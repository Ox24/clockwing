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
              for name in ("streams.cws","events.host","arrivals.txt",
                           "mixed.cws","mixed.txt","sporadic.host","offset.host",
                           "overload.cws","slow.host","tie.txt")}
    # This project is embedded verbatim by the native 'new' command too.
    start = ROOT / "projects/start"
    starter = {
        "name": "Starter project",
        "about": "Edit main.cw and run the tests. The deadline lives in entry.cw. Use the same files locally with clockwing new demo.",
        "files": {p.name: p.read_bytes().decode() for p in sorted(start.glob("*.cw"))},
        "manifests": {"app": (start / "app.cwp").read_bytes().decode()},
        "host": (start / "example.host").read_bytes().decode(),
        "tests": (start / "main.cwt").read_bytes().decode(),
        "calls": (start / "calls.cwr").read_bytes().decode(),
    }
    units = ROOT / "projects/features"
    features = {
        "name": "Module interfaces",
        "about": "Two modules export measure and each keeps its own normalize function private. Inspect their signatures, run the tests or trace a call across files.",
        "files": {p.name: p.read_bytes().decode() for p in sorted(units.glob("*.cw"))},
        "manifests": {"app": (units / "app.cwp").read_bytes().decode()},
        "tests": ((units / "features.cwt").read_text(encoding="utf-8") + "\n" +
                  (units / "plateau.cwt").read_text(encoding="utf-8")),
        "calls": (units / "calls.cwr").read_text(encoding="utf-8").strip(),
    }
    # A deliberately incorrect program for the counterexample exercise.
    # It is kept separate from the verified deployment catalog.
    window = {"name": "Repair a failing function",
              "source": (ROOT / "projects/window/broken.cw").read_text(encoding="utf-8"),
              "fixed": (ROOT / "projects/window/fixed.cw").read_text(encoding="utf-8"),
              "sequence": (ROOT / "projects/window/sequence.cwt").read_text(encoding="utf-8"),
              "resultsSuite": (ROOT / "projects/window/results.cwt").read_text(encoding="utf-8"),
              "tests": "", "calls": ["push(true)", "push(true)", "push(false)"],
              "about": "Find three consecutive set bits. Save the failing test, include the current bit in hit, then run the test and explore again."}
    delay_dir = ROOT / "projects/delay"
    delay = {"name": "Delay line",
             "about": "Read the byte from N calls ago. Check all eight lengths, then reduce history N to history N - 1 and check again.",
             "source": (delay_dir / "delay.cw").read_text(encoding="utf-8"),
             "tests": (delay_dir / "delay.cwt").read_text(encoding="utf-8"),
             "calls": [f"delay[3]({v})" for v in (12, 27, 43, 55, 16)],
             "results": ["0", "0", "0", "12", "27"]}
    trend = {p.name: p.read_bytes().decode("utf-8")
             for p in sorted((ROOT / "projects/trend").iterdir())
             if p.suffix in (".cw", ".cwt", ".host", ".cws", ".route", ".trace")}
    restart_dir = ROOT / "projects/restart"
    restart = {"name": "Recovery after a fault",
               "about": "Hold the trend at Unknown until two samples arrive. Run WebAssembly on calls with a sequence fault and a missed deadline.",
               "source": (restart_dir / "restart.cw").read_text(encoding="utf-8"),
               "tests": (restart_dir / "restart.cwt").read_text(encoding="utf-8"),
               "calls": (restart_dir / "loss.cwr").read_text(encoding="utf-8").splitlines(),
               "results": ["Trend.Unknown"]}
    rolling_dir = ROOT / "projects/rolling"
    rolling = {"name": "Rolling sum",
               "about": "Keep a cached total equal to the sum of the stored bytes. Inspect both checks in a trace or run the fault sequence in WebAssembly.",
               "source": (rolling_dir / "rolling.cw").read_text(encoding="utf-8"),
               "tests": (rolling_dir / "rolling.cwt").read_text(encoding="utf-8"),
               "calls": (rolling_dir / "rolling.cwr").read_text(encoding="utf-8").splitlines(),
               "results": ["17"]}
    page = (rolling_dir / "page.cw").read_text(encoding="utf-8")
    pulse_dir = ROOT / "projects/pulse"
    def pulse_asset(name, title, about, calls, answer):
        return {"name": title, "about": about,
                "source": (pulse_dir / f"{name}.cw").read_text(encoding="utf-8"),
                "tests": (pulse_dir / f"{name}.cwt").read_text(encoding="utf-8"),
                "calls": calls, "results": [answer]}
    pulse = pulse_asset("pulse", "Pulse detector",
        "Two functions compute power for the same samples. Open View IR to follow a reused value. Remove shared and check the same deadline again.",
        ["detect([0; 4], [3, 0, 4, 0])", "detect([3, -3, 0, 0], [4, -4, 0, 0])"],
        "Pulse { energy: 25, peak: 16, burst: true }")
    pulse["script"] = (pulse_dir / "pulse.cwr").read_text(encoding="utf-8").strip()
    windows = pulse_asset("windows", "Sliding windows",
        "Eight overlapping windows use fifteen complex samples. See which products are shared and which assertions execute for each window.",
        ["windows([1; 15], [2; 15])","windows([-128; 15], [-128; 15])"],"[40; 8]")
    wire = {p.name:p.read_bytes().decode("utf-8") for p in sorted((ROOT/"projects/wire").glob("*.cw*"))
            if p.suffix in (".cw",".cwp",".cwt",".cwr")}
    def standalone(folder, key, title, about, calls, candidate):
        path = ROOT / "projects" / folder
        return {"name": title, "about": about, "calls": calls, "candidate": candidate,
                "source": (path / f"{key}.cw").read_text(encoding="utf-8"),
                "tests": (path / f"{key}.cwt").read_text(encoding="utf-8")}
    folds = {
        "decimal": standalone("fold", "decimal", "Decimal digits",
            "Trace the accumulator from 0 to 1093. The four positions have different weights.",
            ["decimal([1, 0, 9, 3])", "decimal([3, 9, 0, 1])", "decimal([9; 4])"], "1093"),
        "cheapest": standalone("fold", "cheapest", "First minimum",
            "Return the index and cost of the first minimum in a prefix. Change < to <= in the body and run the tests.",
            ["cheapest([7, -1, -1, -4], 3)", "cheapest([7, -1, -1, -4], 4)",
             "cheapest([7, -1, -1, -4], 0)"], "some(Pick { at: 1, cost: -1 })"),
        "advance": standalone("fold", "advance", "Maximum range",
            "Each of the 128 positions advances the argument by one. Inspect the instruction count or reduce the deadline.",
            ["advance(255)", "advance(0)"], "383"),
    }
    instances = {
        "decode": standalone("decoder", "decode", "Streaming integer decoder",
            "A first byte starts a new integer. Trace the interrupted prefix, then read the tokens for 300 and 42.",
            ["decode(255, true)", "decode(255, false)", "decode(172, true)",
             "decode(2, false)", "decode(42, true)"], "Token.More"),
        "parallel": standalone("recovery", "parallel", "Nested state",
            "Restart only the child or its whole left branch. The two words on the right keep their history.",
            ["parallel(15, 100, false, false)", "parallel(28, 101, false, true)",
             "parallel(30, 102, true, false)", "parallel(31, 103, false, false)"], "[3, 7, 3, 7]"),
        "transmit": standalone("recovery", "transmit", "Packet sender",
            "A trusted start marker begins an epoch. The eight-bit serial wraps within the epoch.",
            ["transmit(10, false)", "transmit(11, false)", "transmit(30, true)"],
            "Packet { present: true, start: true, seq: 0, sample: 10 }"),
        "receive": standalone("recovery", "receive", "Packet receiver",
            "The calls cross a counter wrap, a gap and an ambiguous jump. Only adjacent observations can yield a change.",
            ["receive(true, true, 255, 12)", "receive(true, false, 0, 5)",
             "receive(true, false, 2, 200)", "receive(true, false, 3, 201)",
             "receive(true, false, 131, 0)", "receive(true, false, 4, 9)",
             "receive(true, true, 0, 25)", "receive(true, false, 1, 21)"],
            "Reading { status: Status.Start, change: none(Delta) }")
    }
    instances["receive"]["script"] = (ROOT / "projects/recovery/receive.cwr").read_text(encoding="utf-8").strip()
    bundle = {"folds": folds, "instances": instances, "wire": wire, "pulse": pulse, "windows": windows, "rolling": rolling, "page": page, "restart": restart, "delay": delay, "trend": trend, "features": features, "window":window, "programs": programs, "mailbox": mailbox, "events":events, "starter": starter,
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


PROOFS = {
    "Transpose": ("inside", "undo", "distinct", "exact_source"),
    "Edit": ("optimal", "implementation", "exact_source"),
    "Center": ("translate", "determined", "exact_source"),
    "Channel": ("quotient", "channel", "exact_source"),
    "Search": ("first_index", "implementation", "exact_source"),
    "Motion": ("exact_source", "accumulated", "reconstruction"),
}
# The edited functions pass their own source checks. For each one Lean
# must prove the NEGATION of the unchanged external specification.
COUNTEREXAMPLES = {
    "Transpose": ("""    ensures { all i in 0..N { all j in 0..N { result[j][i] == rows[i][j] } } }
{
    return map column in 0..N { map row in rows { row[column] } };
}""", """{
    return rows;
}""", "wrong_permutation"),
    "Edit": ("""    var distance = map k in 0..4 { k };
    for i in 0..3 {
        var northwest = distance[0];
        distance[0] = i + 1;
        for j in 0..3 {
            let cost = if a[i] == b[j] { 0 } else { 1 };
            let north = distance[j + 1];
            let west = distance[j];
            distance[j + 1] = min(northwest + cost, 1 + min(north, west));
            northwest = north;
        }
    }
    return distance[3];""",
             "    return if a == b { 0 } else { 1 };", "wrong_distance"),
    "Search": ("    ensures {\n        match result {",
               "    requires { key != 7 }\n    ensures {\n        match result {", "excluded_key"),
    "Motion": ("step difference(p.x)", "step difference(p.y)", "wrong_axis"),
}


def author(cli, module, negative=False):
    """Check only the reviewed proof supplements from this trusted tree."""
    src = ROOT / "programs" / (module.lower()+".cw")
    spec = src.with_name(module+".lean.inc").read_bytes()
    claims = PROOFS[module]
    if negative:
        before, after, theorem = COUNTEREXAMPLES[module]
        s = src.read_bytes().decode("utf-8")
        assert s.count(before) == 1
        marker = b"-- End of shared specification."
        assert spec.count(marker) == 1
        spec = spec.split(marker)[0] + src.with_name(module+".reject.lean.inc").read_bytes()
        claims = (theorem,)
        with tempfile.TemporaryDirectory() as work:
            modified = Path(work) / src.name
            modified.write_bytes(s.replace(before, after).encode())
            base = run(cli, "verify", modified, "--lean")
    else:
        base = run(cli, "verify", src, "--lean")
    check_proof(base, spec, module, claims)


def check_proof(base, spec, module, claims):
    """Only use reviewed proof supplements from this trusted checkout."""
    proof = base.replace(b"\r\n", b"\n") + b"\n" + spec
    check = subprocess.run(["lean", "--tstack=65536", "-j1", "--stdin"], input=proof, cwd=ROOT,
                           stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=900)
    if check.returncode:
        raise RuntimeError(check.stdout.decode("utf-8", "replace")[-4000:])
    check_axioms(check.stdout, ["LibraryProof.verified", *(module + "." + claim for claim in claims)])
    print("Lean checked", module, ", ".join(claims), flush=True)


def check_axioms(log, required):
    if b"sorry" in log or b"warning:" in log or b"error:" in log:
        raise RuntimeError(log.decode("utf-8", "replace")[-4000:])
    for line in log.splitlines():
        if b"depends on axioms: [" in line:
            axioms = set(line.split(b"depends on axioms: [")[1].removesuffix(b"]").split(b", "))
            if not axioms <= {b"propext", b"Classical.choice", b"Quot.sound"}:
                raise RuntimeError("Unexpected axioms "+line.decode("utf-8", "replace"))
    for theorem in required:
        if not any(line.startswith(f"'{theorem}' ".encode()) for line in log.splitlines()):
            raise RuntimeError("Lean did not report "+theorem)


def extension(cli):
    for module in PROOFS:
        author(cli, module)
    for module in COUNTEREXAMPLES:
        author(cli, module, negative=True)


def scope(cli):
    """Proving an entry must not be reported as proving its entire library."""
    with tempfile.TemporaryDirectory() as work:
        source=Path(work)/"sample.cw"
        source.write_bytes(b"""fn sample[N in 1..=4](xs:[u8;N])->u8
    ensures { N != 2 || result == xs[1 % N] }
{
    return xs[0];
}
entry sample[3] deadline 120us fallback 0;
""")
        run(cli,"check",source)
        bad=subprocess.run([cli,"verify",source],capture_output=True,timeout=300)
        reason=bad.stdout+bad.stderr
        assert bad.returncode==1 and b"sample[2]" in reason and b"counterexample" in reason,reason
        good=run(cli,"verify",source,HOST)
        assert b"Origin.from_source" in good and b"LibraryProof.verified" not in good,good
        print("Proof scope distinguishes an admissible entry and a false unused contract",flush=True)


def generate(cli, out, verify=False, arm=False, kit=False, full=False):
    for name, spec in cases().items():
        src = Path("programs") / (name + ".cw")
        print("Checking", src, flush=True)
        actual = run(cli, "eval", src, *spec["calls"]).decode("utf-8").splitlines()
        assert actual == spec["results"], (name, spec["results"], actual)
        run(cli, "check", src)
        assert b"functional calls only" in run(cli, "test", src, src.with_suffix(".cwt"))
        if verify and (full or spec.get("library") or name in ("filter", "center", "segments", "credit")):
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
        scope(cli)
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
    ap.add_argument("--proof",action="store_true",help="Check external specifications and prove counterexamples for selected mutations")
    ap.add_argument("--full", action="store_true", help="Also check every generated proof with the CLI")
    args = ap.parse_args()
    tool = ROOT / ("" if args.kit else "target/release") / ("clockwing" + EXE)
    folder = ROOT / ("programs/generated" if args.kit else "dist/programs")
    if args.proof:
        extension(tool)
    else:
        generate(tool, folder, args.verify or args.full, args.arm, args.kit, args.full)
