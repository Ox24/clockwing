"""Build distributable compilers without embedding local checkout paths.

Use a Rust flag for the entire dependency graph. Panic locations in an
inlined function can include the path of a local crate. Passing the flag
only to the final cargo rustc command leaves that path in the executable.
"""
import argparse
from base64 import b64encode
import os
from pathlib import Path
import subprocess

ROOT = Path(__file__).resolve().parents[1]
WEB = "wasm32-unknown-unknown"
LINUX = "x86_64-unknown-linux-musl"
SEP = "\x1f"


def environment(root, source):
    env = dict(source)
    if "CARGO_ENCODED_RUSTFLAGS" in env:
        flags = env["CARGO_ENCODED_RUSTFLAGS"].split(SEP) if env["CARGO_ENCODED_RUSTFLAGS"] else []
    else:
        flags = env.get("RUSTFLAGS", "").split()
    # rustc remaps textually. Path spellings may differ on Windows.
    for prefix in dict.fromkeys((str(root), root.as_posix())):
        flags.append(f"--remap-path-prefix={prefix}=.")
    env["CARGO_ENCODED_RUSTFLAGS"] = SEP.join(flags)
    return env


def portable(data, label, root=ROOT):
    raw = data.lower()
    for path in (str(root), root.as_posix()):
        if path.encode().lower() in raw or path.encode("utf-16-le").lower() in raw:
            raise RuntimeError(f"Local checkout path in {label}. Rebuild with tools/toolchain.py")
    return data


def embedded(module, script, root=ROOT):
    portable(module, "compiler.wasm", root)
    # Inspect before base64 encoding. Reject stale or substituted
    # offline copies even if the source Wasm has already been rebuilt.
    anchor = b'window.clockwingOffline={"wasm": "'
    if script.count(b"window.clockwingOffline=") != 1 or not script.startswith(
            anchor + b64encode(module) + b'", "examples": '):
        raise RuntimeError("Embedded compiler differs. Rebuild the workbench with tools/site.py")


def cargo(*args):
    subprocess.run(["cargo", *args], cwd=ROOT, env=environment(ROOT, os.environ), check=True)


def compilers():
    cargo("build", "--release", "--locked", "--bin", "clockwing")
    cli = ROOT/"target/release"/("clockwing.exe" if os.name == "nt" else "clockwing")
    portable(cli.read_bytes(), cli.name)
    cargo("build", "--locked", "--release", "--target", WEB, "--lib")
    module = ROOT/"target"/WEB/"release/clockwing_lang.wasm"
    (ROOT/"site").mkdir(exist_ok=True)
    (ROOT/"site/compiler.wasm").write_bytes(portable(module.read_bytes(), module.name))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    platform = parser.add_mutually_exclusive_group()
    platform.add_argument("--windows", action="store_true", help="build the native MSVC release CLI")
    platform.add_argument("--linux", action="store_true", help="build the x86-64 musl CLI")
    args = parser.parse_args()
    if args.windows:
        if os.name != "nt":
            parser.error("--windows requires an MSVC Rust toolchain on Windows")
        cargo("rustc", "--release", "--locked", "--target-dir", "target/repro",
              "--bin", "clockwing", "--", "-Clink-arg=/Brepro")
        path = ROOT/"target/repro/release/clockwing.exe"
    elif args.linux:
        cargo("build", "--release", "--locked", "--target", LINUX, "--bin", "clockwing")
        path = ROOT/"target"/LINUX/"release/clockwing"
    else:
        compilers()
        return
    portable(path.read_bytes(), path.name)
    print(path.relative_to(ROOT))


if __name__ == "__main__":
    main()
