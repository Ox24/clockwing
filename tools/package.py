"""Make portable release archives from tested outputs, with an explicit file list.

Pass --windows EXE and/or --linux BIN. Always produces both papers and the offline
workbench. The executables are copied, never run by this script.
"""
import argparse
from gzip import GzipFile
from hashlib import sha256
from io import BytesIO
from pathlib import Path
import re
import subprocess
import tarfile
import zipfile

ROOT = Path(__file__).resolve().parents[1]
DIST = ROOT / "dist"
DEST = DIST / "release"
VERSION = re.search(r'^version = "([^"]+)"', (ROOT / "Cargo.toml").read_text(), re.M)[1]
NAME = "clockwing-" + VERSION
FILES = ("task.rs", "task.wasm", "direct.wasm", "Module.lean", "Timing.lean", "Scan.lean", "scan.smt2",
         "admission.txt", "listing.txt", "replay.txt")


def digest(files):
    return "".join(f"{sha256(data).hexdigest()}  {file}\n" for file, data in sorted(files.items())).encode()


def archive(files, suffix, linux=False):
    base = NAME + "-" + suffix
    for key, data in files.items():
        if str(ROOT).encode() in data or ROOT.as_posix().encode() in data:
            raise RuntimeError(f"Local checkout path in {key}. Rebuild with path remapping.")
    path = DEST / (base + (".tar.gz" if linux else ".zip"))
    files = dict(files, **{"CONTENTS.sha256": digest(files)})
    if linux:
        with path.open("wb") as raw, GzipFile(filename="", mode="wb", fileobj=raw, mtime=0) as gz:
            with tarfile.open(fileobj=gz, mode="w") as tar:
                for file, data in sorted(files.items()):
                    info = tarfile.TarInfo(f"{base}/{file}")
                    info.size = len(data)
                    info.mode = 0o755 if file == "clockwing" else 0o644
                    tar.addfile(info, BytesIO(data))
        with tarfile.open(path) as check:
            for info in check:
                assert info.isfile() and check.extractfile(info).read() == files[info.name.split("/", 1)[1]]
                if info.name.endswith("/clockwing"):
                    assert info.mode & 0o111 == 0o111
            assert len(check.getnames()) == len(files)
    else:
        with zipfile.ZipFile(path, "w") as z:
            for file, data in sorted(files.items()):
                info = zipfile.ZipInfo(f"{base}/{file}", (2026, 12, 24, 0, 0, 0))
                info.create_system = 3
                info.external_attr = 0o100644 << 16
                z.writestr(info, data, compress_type=zipfile.ZIP_DEFLATED)
        with zipfile.ZipFile(path) as check:
            assert len(check.namelist()) == len(files)
            for file, data in files.items():
                assert check.read(f"{base}/{file}") == data
    print(path.name, len(files), "files,", path.stat().st_size, "bytes")
    return path


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--windows", type=Path)
    parser.add_argument("--linux", type=Path)
    args = parser.parse_args()
    DEST.mkdir(parents=True, exist_ok=True)
    revision = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=ROOT, text=True).strip()
    common = {"SOURCE.txt": f"https://github.com/Ox24/clockwing/tree/{revision}\n".encode()}
    for pattern in ["docs/*.md", "proofs/*.lean", "profiles/*.host", "examples/*.cw", "traces/*.trace", "traces/*.bus",
                    "lean-toolchain", "CITATION.cff", "research/results/desktop/*.csv",
                    "research/results/desktop/*.json", "research/results/summary.json",
                    "research/results/wasm.json", "site/inspector.js", "tools/inspect_wasm.mjs",
                    "validation/check.py", "validation/reference.py", "validation/wasm.py",
                    "validation/README.md", "research/results/validation.json",
                    "networks/*.cw", "networks/*.host", "networks/*.trace", "networks/*.route",
                    "research/results/route*.csv", "research/results/route.json",
                    "research/results/route-validation.json"]:
        for p in ROOT.glob(pattern):
            common[p.relative_to(ROOT).as_posix()] = p.read_bytes()
    for task in sorted((ROOT / "examples").glob("*.cw")):
        for name in FILES:
            common[f"generated/{task.stem}/{name}"] = (DIST / task.stem / name).read_bytes()
        if (ROOT / "traces" / (task.stem + ".bus")).exists():
            common[f"generated/{task.stem}/capture.txt"] = (DIST / task.stem / "capture.txt").read_bytes()
    for node in sorted((ROOT/"networks").glob("*.cw")):
        for file in ("direct.wasm", "Timing.lean", "Scan.lean", "scan.smt2", "Module.lean"):
            common[f"networks/generated/{node.stem}/{file}"] = (DIST/"networks"/node.stem/file).read_bytes()
    for file in ("Route.lean", "replay.csv", "timing.txt"):
        common["networks/generated/"+file] = (DIST/"networks"/file).read_bytes()
    site = DIST / "offline"
    for pattern in ("*.html", "*.js", "*.css", "Route.lean", "brand/*.svg", "brand/swallow.png",
                    "clockwing.pdf", "clockwing-routes.pdf", "citation.bib", "route-citation.bib"):
        for p in site.glob(pattern):
            common["workbench/" + p.relative_to(site).as_posix()] = p.read_bytes()
    if b"window.clockwingOffline=" not in common["workbench/engine.js"]:
        raise RuntimeError("Run python tools/site.py before packing")
    packages = []
    for name in ("clockwing.pdf", "clockwing-routes.pdf"):
        paper = DEST / name
        paper.write_bytes((ROOT / "output/pdf" / name).read_bytes())
        if common["workbench/" + name] != paper.read_bytes():
            raise RuntimeError(f"Workbench copy of {name} is stale")
        packages.append(paper)
    common["START.md"] = (ROOT / "tools/START.md").read_bytes()
    packages.append(archive(common, "offline"))
    if args.windows:
        exe = args.windows.read_bytes()
        if not exe.startswith(b"MZ"):
            raise ValueError("expected Windows executable")
        packages.append(archive({**common, "clockwing.exe": exe}, "windows-x86_64"))
    if args.linux:
        binary = args.linux.read_bytes()
        if not binary.startswith(b"\x7fELF\x02\x01") or binary[18:20] != b"\x3e\x00":
            raise ValueError("expected x86-64 ELF")
        packages.append(archive({**common, "clockwing": binary}, "linux-x86_64", linux=True))
    (DEST / "SHA256SUMS").write_bytes(digest({p.name: p.read_bytes() for p in packages}))


if __name__ == "__main__":
    main()
