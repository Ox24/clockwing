"""Check both Wasm targets with Wasmtime, using the existing differential corpus.

Requires wasmtime==51.0.0, Node and the regular tools/build.py outputs.
The optional --kit reads the two modules per task from a published offline ZIP.
"""
from argparse import ArgumentParser
from hashlib import sha256
from importlib.metadata import version
import json
from pathlib import Path
import subprocess
from zipfile import ZipFile
import wasmtime as wasm

ROOT = Path(__file__).resolve().parents[1]
DIST = ROOT / "dist"
ROWS = 10_000


def test(engine, driver, data, inputs, expected):
    config = wasm.Store(engine)
    config.set_fuel(max(500_000_000, (len(inputs)//152)*50_000))
    module = wasm.Module(engine, data)
    if module.imports:
        raise ValueError("unexpected controller import")
    task = wasm.Instance(config, module, [])
    exports = task.exports(config)
    env = [exports[k] for k in ("put", "get", "begin", "finish")]
    harness = wasm.Instance(config, driver, env).exports(config)
    memory = harness["buffer"]
    if memory.write(config, inputs) != len(inputs):
        raise ValueError("partial input write")
    harness["replay"](config)
    result = memory.read(config, len(inputs), len(inputs) + len(expected))
    if result != expected:
        first = next(i for i, value in enumerate(result) if value != expected[i])
        raise ValueError(f"mismatch at row {first // 129}, byte {first % 129} of result record")
    return sha256(data).hexdigest()


def main():
    parser = ArgumentParser()
    parser.add_argument("--kit", type=Path)
    parser.add_argument("--original", action="store_true",
                        help="use the five original examples for historical archives")
    parser.add_argument("--output", type=Path, default=ROOT/"tmp/wasmtime.json")
    parser.add_argument("--compare", type=Path,
                        help="Check corpus and direct-module identity against a saved result")
    args = parser.parse_args()
    subprocess.run(["node", "tools/differential.mjs", "--vectors"], cwd=ROOT, check=True)
    opt = wasm.Config()
    opt.consume_fuel = True
    engine = wasm.Engine(opt)
    driver = wasm.Module(engine, (ROOT / "research/driver.wat").read_text(encoding="utf-8"))
    report = {"wasmtime": version("wasmtime"), "distinct_rows": 0, "controller_scans": 0,
              "modules": {}}
    kit = {}
    if args.kit:
        with ZipFile(args.kit) as archive:
            for info in archive.infolist():
                key = info.filename.split("/", 1)
                if len(key) == 2 and key[1].startswith(("generated/","devices/generated/")) and key[1].endswith(".wasm"):
                    if info.file_size > 1024 * 1024 or key[1] in kit or len(kit) >= 12:
                        raise ValueError("invalid kit module")
                    kit[key[1]] = archive.read(info)
        report["offline_zip_sha256"] = sha256(args.kit.read_bytes()).hexdigest()
    tasks = sorted((ROOT / "examples").glob("*.cw"))
    if not args.original:
        tasks.append(ROOT/"devices/rank.cw")
    if args.kit and len(kit) != 2 * len(tasks):
        raise ValueError("unexpected archive module set. Use --original for pre-0.6 releases")
    for task in tasks:
        name = task.stem
        folder = (DIST/"devices" if name=="rank" else DIST) / name
        prefix = "devices/generated" if name=="rank" else "generated"
        inputs = (folder/"inputs.bin").read_bytes()
        expected = (folder/"expected.bin").read_bytes()
        if len(inputs) != ROWS * 152 or len(expected) != ROWS * 129:
            raise ValueError("invalid test vectors")
        report["distinct_rows"] += ROWS
        item = {"input_sha256": sha256(inputs).hexdigest(), "expected_sha256": sha256(expected).hexdigest()}
        for file in ("direct.wasm", "task.wasm"):
            data = kit[f"{prefix}/{name}/{file}"] if args.kit else (folder/file).read_bytes()
            item[file] = test(engine, driver, data, inputs, expected)
            report["controller_scans"] += ROWS
            print(name, file, ROWS, "agree", flush=True)
        report["modules"][name] = item
    if args.compare:
        baseline = json.loads(args.compare.read_bytes())
        if args.kit:
            # The original published record includes the ZIP digest. A
            # build-time record can pin all modules before packaging, but
            # cannot contain the digest of the archive containing it.
            recorded = dict(report)
            if "offline_zip_sha256" not in baseline:
                recorded.pop("offline_zip_sha256")
            if baseline != recorded:
                raise ValueError("the release kit or its full verification record has changed")
        if set(baseline["modules"]) != set(report["modules"]):
            raise ValueError("task set changed")
        for task, entry in report["modules"].items():
            for name in ("input_sha256", "expected_sha256", "direct.wasm"):
                if entry[name] != baseline["modules"][task][name]:
                    raise ValueError(f"{task} {name} differs from the reference run")
        print("Released direct modules and test vectors reproduced")
    args.output.parent.mkdir(exist_ok=True, parents=True)
    args.output.write_bytes((json.dumps(report, indent=2, sort_keys=True) + "\n").encode())
    print(report["distinct_rows"], "distinct rows,", report["controller_scans"], "Wasmtime scans")


if __name__ == "__main__":
    main()
