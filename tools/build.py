"""Build the native CLI, portable targets, optional proofs and web compiler."""
import argparse
import build_record
import delivery
import devices
import systems
import programs
import json
import os
from pathlib import Path
import toolchain
import trend
import subprocess

ROOT = Path(__file__).resolve().parents[1]
OUT = ROOT / "dist"
EXE = ".exe" if os.name == "nt" else ""
CLI = ROOT / "target/release" / ("clockwing" + EXE)
TRIPLE = "wasm32-unknown-unknown"


def run(*args, **kwargs):
    return subprocess.run(list(map(str, args)), check=True, **kwargs)


def generate(name, verify, arm, group="examples"):
    src = Path(group) / (name + ".cw")
    profile = Path("profiles") / ("pac.host" if name == "diverter" else "local.host")
    if src.with_suffix(".host").is_file():
        profile = src.with_suffix(".host")
    trace = Path("traces" if group=="examples" else group) / (name + ".trace")
    base = (OUT if group=="examples" else OUT / group) / name
    base.mkdir(exist_ok=True, parents=True)
    for mode, file, args in [
        ("build", "task.rs", [profile]),
        ("lean", "Timing.lean", [profile]),
        ("vc", "Scan.lean", []),
        ("smt", "scan.smt2", []),
        ("run", "replay.txt", [profile, trace]),
        ("ir", "listing.txt", []),
        ("guard", "guard.v", [profile, "--rtl"]),
        ("guard", "Guard.lean", [profile, "--lean"]),
        ("check", "admission.txt", [profile]),
    ]:
        data = run(CLI, mode, src, *args, stdout=subprocess.PIPE).stdout
        (base / file).write_bytes(data.replace(b"\r\n", b"\n"))
    (base / "direct.wasm").write_bytes(run(CLI, "wasm", src, profile, stdout=subprocess.PIPE).stdout)
    proof = run("node", "tools/inspect_wasm.mjs", base / "direct.wasm", "--lean", stdout=subprocess.PIPE)
    (base / "Module.lean").write_bytes(proof.stdout.replace(b"\r\n", b"\n"))
    if verify:
        run("node", "tools/inspect_wasm.mjs", base / "direct.wasm", "--check", base / "Module.lean")
        for path in ["Timing.lean", "Scan.lean", "Guard.lean"]:
            report = run("lean", base / path, stdout=subprocess.PIPE).stdout.decode()
            if "sorry" in report or "warning:" in report or "error:" in report:
                raise RuntimeError(report)
        verdict = run("z3", "-T:20", base/"scan.smt2", stdout=subprocess.PIPE).stdout.split()
        if verdict != [b"sat", b"unsat"]:
            raise RuntimeError((name, verdict))
    options = ["--edition=2021", "-Copt-level=s", "-Coverflow-checks=yes", "-Cpanic=abort",
               f"--remap-path-prefix={ROOT}=."]
    run("rustc", *options, "--target", TRIPLE, "--crate-type=cdylib", "-Cstrip=symbols",
        "-Clink-arg=--max-memory=131072", "-Clink-arg=-zstack-size=65536",
        base/"task.rs", "-o", base/"task.wasm")
    rlib = base/"libgenerated.rlib"
    run("rustc", *options, "--crate-name=generated", "--crate-type=rlib",
        base/"task.rs", "-o", rlib)
    if arm:
        run("rustc", *options, "--target", "thumbv7em-none-eabihf",
            "--crate-name=generated", "--crate-type=rlib", base/"task.rs",
            "-o", base/"libgenerated-arm.rlib")
    run("rustc", *options, "tools/runner.rs", "--extern", f"generated={rlib}",
        "-o", base/("runner" + EXE))
    entry = dict(name=name, source=src.read_text(encoding="utf-8"),
                 profile=profile.read_text(encoding="utf-8"), trace=trace.read_text(encoding="utf-8"))
    if group == "timed":
        entry["clocked"] = True
    if group == "devices":
        entry["driver"] = True
    if group == "blocks":
        entry["blocks"] = True
    capture = trace.with_suffix(".bus")
    events = trace.with_suffix(".guard")
    if events.exists():
        entry["guard"] = events.read_text(encoding="utf-8")
        out = run(CLI, "guard", src, profile, "--replay", events, stdout=subprocess.PIPE).stdout
        (base / "guard.txt").write_bytes(out.replace(b"\r\n", b"\n"))
    if capture.exists():
        entry["bus"] = capture.read_text(encoding="utf-8")
        out = run(CLI, "bus", src, profile, capture, stdout=subprocess.PIPE).stdout
        (base / "capture.txt").write_bytes(out.replace(b"\r\n", b"\n"))
    if name in devices.PROGRAMS:
        entry.update(devices.generate(CLI, OUT, name, verify, arm))
    return entry


def network(verify):
    route = Path("networks/cooling.route")
    dest = OUT/"networks"
    dest.mkdir(parents=True, exist_ok=True)
    for name, args in [("Route.lean", ["--lean"]), ("timing.txt", []),
                       ("replay.csv", ["--replay", "networks/temperatures.trace"])]:
        data = run(CLI, "route", route, *args, stdout=subprocess.PIPE).stdout
        (dest/name).write_bytes(data.replace(b"\r\n", b"\n"))
    if verify:
        run(CLI, "route", route, "--verify")
    for task in sorted(Path("networks").glob("*.cw")):
        d = dest/task.stem
        d.mkdir(exist_ok=True)
        for mode, file in [("vc", "Scan.lean"), ("lean", "Timing.lean"),
                           ("wasm", "direct.wasm"), ("smt", "scan.smt2")]:
            host = [task.with_suffix(".host")] if mode in ("lean", "wasm") else []
            data = run(CLI, mode, task, *host, stdout=subprocess.PIPE).stdout
            (d/file).write_bytes(data if mode == "wasm" else data.replace(b"\r\n", b"\n"))
        rtl = run(CLI, "guard", task, task.with_suffix(".host"), "--rtl", stdout=subprocess.PIPE)
        (d/"guard.v").write_bytes(rtl.stdout.replace(b"\r\n", b"\n"))
        guard = run(CLI, "guard", task, task.with_suffix(".host"), "--lean", stdout=subprocess.PIPE)
        (d/"Guard.lean").write_bytes(guard.stdout.replace(b"\r\n", b"\n"))
        if verify:
            result = run("lean", d/"Guard.lean", stdout=subprocess.PIPE).stdout
            if b"sorry" in result or b"warning:" in result or b"GuardInstance.handoff" not in result:
                raise RuntimeError(result)
        inspector = ["node", "tools/inspect_wasm.mjs", d/"direct.wasm"]
        proof = run(*inspector, "--lean", stdout=subprocess.PIPE)
        (d/"Module.lean").write_bytes(proof.stdout.replace(b"\r\n", b"\n"))
        if verify:
            run(*inspector, "--check", d/"Module.lean")


def timed_network(verify):
    route = Path("timed/warm.route")
    dest = OUT/"timed"
    for name, args in [("Route.lean", ["--lean"]), ("timing.txt", []),
                       ("replay.csv", ["--replay", "timed/warm-source.trace"])]:
        data = run(CLI, "route", route, *args, stdout=subprocess.PIPE).stdout
        (dest/name).write_bytes(data.replace(b"\r\n", b"\n"))
    if verify:
        run(CLI, "route", route, "--verify")


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--verify", action="store_true", help="Require Lean 4 and z3")
    parser.add_argument("--arm", action="store_true",
                        help="Also compile each standalone task for thumbv7em-none-eabihf")
    args = parser.parse_args()
    os.chdir(ROOT)
    inputs = build_record.begin(ROOT)
    toolchain.compilers()
    examples = [generate(p.stem, args.verify, args.arm) for p in sorted(Path("examples").glob("*.cw"))]
    for group in ("timed", "devices", "blocks"):
        examples.extend(generate(p.stem, args.verify, args.arm, group)
                        for p in sorted(Path(group).glob("*.cw")))
    Path("site/examples.json").write_bytes((json.dumps(examples, indent=2) + "\n").encode())
    network(args.verify)
    timed_network(args.verify)
    delivery.generate(CLI, OUT, args.verify)
    systems.generate(CLI, OUT, args.verify)
    trend.generate(CLI, OUT / "trend", args.verify)
    programs.generate(CLI, OUT/"programs", args.verify, args.arm)
    run("node", "tools/differential.mjs")
    run("node", "tools/wasm_cases.mjs")
    build_record.finish(ROOT, inputs)


if __name__ == "__main__":
    main()
