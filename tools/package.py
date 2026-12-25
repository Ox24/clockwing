"""Make portable release archives from tested outputs, with an explicit file list.

Pass --windows EXE and/or --linux BIN. Always produces the seven manuscripts and the offline
workbench. The executables are copied, never run by this script.
"""
import argparse
from gzip import GzipFile
from hashlib import sha256
from io import BytesIO
from pathlib import Path
from posixpath import dirname, join, normpath
import re
import subprocess
import tarfile
import zipfile

if __package__:
    from .toolchain import embedded, portable
    from . import build_record, programs, trend
else:
    from toolchain import embedded, portable
    import build_record, programs, trend

ROOT = Path(__file__).resolve().parents[1]
DIST = ROOT / "dist"
DEST = DIST / "release"
VERSION = re.search(r'^version = "([^"]+)"', (ROOT / "Cargo.toml").read_text(), re.M)[1]
NAME = "clockwing-" + VERSION
FILES = ("task.rs", "task.wasm", "direct.wasm", "Module.lean", "Delivery.lean", "Origin.lean", "Expansion.lean", "Timing.lean", "Scan.lean", "scan.smt2",
         "admission.txt", "listing.txt", "replay.txt", "guard.v", "Guard.lean")
SOURCE_PATHS = ("Cargo.toml", "Cargo.lock", "lakefile.toml", "lake-manifest.json", "README.md", "CITATION.cff", "lean-toolchain",
                "src", "tests", "editors", "kernel", "devices", "blocks", "systems", "events", "programs", "projects", "hosts", "examples", "networks", "timed", "profiles", "traces", "proofs",
                "research", "validation", "tools", "paper", "output/pdf", "brand", "docs", "site")


def sources(revision):
    # Do not glob a checkout. Only committed files under the release roots
    # can become sources, even when the build directory contains other work.
    result = {}
    data = subprocess.check_output(["git", "archive", "--format=tar", revision, "--", *SOURCE_PATHS], cwd=ROOT)
    with tarfile.open(fileobj=BytesIO(data), mode="r:") as tree:
        for entry in tree:
            if entry.isdir():
                continue
            if not entry.isfile() or normpath(entry.name) != entry.name or entry.name.startswith(("/", "..")):
                raise ValueError(f"Unexpected source entry {entry.name}")
            content = tree.extractfile(entry).read()
            if content != (ROOT/entry.name).read_bytes():
                raise RuntimeError(f"Checkout differs from {revision} in {entry.name}")
            result[entry.name] = content
    result["START.md"] = result.pop("tools/START.md")
    return result


def local_links(text):
    """Read inline destinations in the Markdown subset used in the kit.

    Size-qualified calls in code also use ](. Mask code spans rather than
    removing link labels so links with a code-formatted title are checked.
    """
    prose = re.sub(r"^ {0,3}(\x60{3,}|~{3,})[^\n]*\n.*?^ {0,3}\1[ \t]*\r?$",
                   "", text, flags=re.M | re.S)
    prose = re.sub(r"(?<!\x60)(\x60+)(?!\x60)[^\n]*?(?<!\x60)\1(?!\x60)", "code", prose)
    for url in re.findall(r"\]\(([^)\s]+)", prose):
        if url.startswith(("https://", "http://", "mailto:")):
            continue
        path = re.split("[#?]", url, maxsplit=1)[0]
        if path:
            yield path


def check_links(files):
    # The guide is read at the kit root and all relative Markdown paths
    # must resolve without a connection, including links to source files.
    folders = {dirname(p) for p in files}
    for path, data in files.items():
        if not path.endswith(".md"):
            continue
        for ref in local_links(data.decode("utf-8")):
            dest = normpath(join(dirname(path), ref))
            if dest not in files and dest not in folders:
                raise RuntimeError(f"Missing local kit link in {path} to {ref}")


def digest(files):
    return "".join(f"{sha256(data).hexdigest()}  {file}\n" for file, data in sorted(files.items())).encode()


def archive(files, suffix, linux=False):
    base = NAME + "-" + suffix
    for key, data in files.items():
        portable(data, key)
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


def editor(path, sources):
    """Compare every contributed file, then emit a time-independent VSIX."""
    import json
    from xml.etree import ElementTree
    prefix = "editors/vscode/"
    entries = {"extension/"+name.removeprefix(prefix).replace("README.md","readme.md"): data
               for name,data in sources.items() if name.startswith(prefix)}
    package = json.loads(entries["extension/package.json"])
    if package["version"] != VERSION or set(package["contributes"]) != {"languages","grammars","snippets","problemMatchers"}:
        raise ValueError("unexpected editor version or contributions")
    if any(key in package for key in ("main","browser","scripts","activationEvents","dependencies")):
        raise ValueError("the clockwing syntax package must be declarative")
    with zipfile.ZipFile(path) as src:
        for name in ("extension.vsixmanifest","[Content_Types].xml"):
            entries[name] = src.read(name)
        if sorted(src.namelist()) != sorted(entries) or any(src.read(k)!=v for k,v in entries.items()):
            raise ValueError("VSIX does not match the editor source")
    metadata = ElementTree.fromstring(entries["extension.vsixmanifest"])
    identity = metadata.find(".//{*}Identity")
    if identity is None or any(identity.attrib.get(k) != package[v] for k,v in
                               [("Version","version"),("Id","name"),("Publisher","publisher")]):
        raise ValueError("VSIX has a different identity")
    dest = DEST / (NAME + "-vscode.vsix")
    with zipfile.ZipFile(dest,"w") as archive:
        for file,data in sorted(entries.items()):
            info = zipfile.ZipInfo(file,(2026,12,24,0,0,0))
            info.create_system = 3
            info.external_attr = 0o100644 << 16
            archive.writestr(info,data,compress_type=zipfile.ZIP_DEFLATED)
    return dest


def contents(revision):
    """Source files, generated evidence and offline pages shared by every kit."""
    build_record.check(ROOT)
    common = sources(revision)
    common["SOURCE.txt"] = f"https://github.com/Ox24/clockwing/tree/{revision}\n".encode()
    for task in sorted(Path(p) for p in common if p.startswith("examples/") and p.endswith(".cw")):
        for name in FILES:
            common[f"generated/{task.stem}/{name}"] = (DIST / task.stem / name).read_bytes()
        if f"traces/{task.stem}.guard" in common:
            common[f"generated/{task.stem}/guard.txt"] = (DIST / task.stem / "guard.txt").read_bytes()
        if f"traces/{task.stem}.bus" in common:
            common[f"generated/{task.stem}/capture.txt"] = (DIST / task.stem / "capture.txt").read_bytes()
    common["generated/diverter/Quote.lean"] = (DIST / "diverter/Quote.lean").read_bytes()
    for name, example in programs.cases().items():
        if not example.get("library"):
            for file in programs.FILES:
                common[f"programs/generated/{name}/{file}"] = (DIST/"programs"/name/file).read_bytes()
    for group in ("timed", "blocks"):
        for task in sorted(Path(p) for p in common if p.startswith(group + "/") and p.endswith(".cw")):
            for name in FILES:
                common[f"{group}/generated/{task.stem}/{name}"] = (DIST/group/task.stem/name).read_bytes()
    for node in sorted(Path(p) for p in common if p.startswith("networks/") and p.endswith(".cw")):
        for file in ("direct.wasm", "Delivery.lean", "Expansion.lean", "Origin.lean", "Timing.lean", "Scan.lean", "scan.smt2", "Module.lean", "guard.v", "Guard.lean"):
            common[f"networks/generated/{node.stem}/{file}"] = (DIST/"networks"/node.stem/file).read_bytes()
    for file in ("Route.lean", "replay.csv", "timing.txt"):
        common["networks/generated/"+file] = (DIST/"networks"/file).read_bytes()
        common["timed/generated/"+file] = (DIST/"timed"/file).read_bytes()
    for n in ("diverter","limit","settle","rank"):
        names = ["Device.lean","controller.rs","trace.csv","layout.txt"]
        if n in ("diverter","settle"):
            names.append("faults.csv")
        if n == "rank":
            names.extend([*FILES, "Tracking.lean"])
        for file in names:
            common[f"devices/generated/{n}/{file}"] = (DIST/"devices"/n/file).read_bytes()
    for n,count in (("control",3),("strict",1),("complete",1)):
        entries=["System.lean","schedule.txt"]+[f"task-{i}.wasm" for i in range(count)]
        if n=="strict":
            entries.append("Boundary.lean")
        for entry in entries:
            common[f"systems/generated/{n}/{entry}"]=(DIST/"systems"/n/entry).read_bytes()
    for name,count in (("streams",2),("mixed",3),("overload",2)):
        entries=["Miss.lean","miss.txt"] if name=="overload" else ["System.lean","schedule.txt","timeline.txt"]
        for entry in entries+[f"task-{i}.wasm" for i in range(count)]:
            common[f"events/generated/{name}/{entry}"]=(DIST/"events"/name/entry).read_bytes()
    for entry in trend.FILES:
        common[f"projects/trend/generated/{entry}"] = (DIST/"trend"/entry).read_bytes()
    site = DIST / "offline"
    for asset in ("editor.html", "editor.css", "editor.js", "syntax.js", "run.js", "program-data.js", "project.html", "project.css", "project.js", "project-ui.js", "project-data.js",
                  "clockwing-language.pdf", "language-citation.bib", "index.html", "home.css", "home.js", "roadmap.html", "roadmap.css", "core.html", "events.html", "events.js", "events.css", "mixed.html", "mixed.css", "mixed.js", "history.html", "history.css", "history.js", "invariants.html", "invariants.css", "invariants.js", "proofs.html", "proofs.css", "proofs.js", "recovery.html", "recovery.css", "recovery.js", "guide.js", "studies.html", "lab.html", "evidence.js", "route.html", "route.js", "route.css", "route-data.js",
                  "timer.js", "timer.css", "timer.html", "domain.html", "domain.css", "domain.js", "register.js",
                  "Tracking.lean", "clockwing-latches.pdf", "latch-citation.bib",
                  "engine.js", "inspector.js", "paths.js", "meter.js", "meter.css", "lab.js", "style.css", "timing.js", "guard.js", "Route.lean",
                  "brand/icon.svg", "brand/clockwing.svg", "brand/banner.svg", "brand/banner-dark.svg",
                  "brand/swallow.png", "clockwing.pdf", "clockwing-routes.pdf", "clockwing-guard.pdf", "clockwing-timer.pdf",
                  "citation.bib", "route-citation.bib", "guard-citation.bib", "timer-citation.bib",
                  "clockwing-refinement.pdf", "refinement-citation.bib"):
        common["workbench/" + asset] = (site / asset).read_bytes()
    embedded((ROOT/"site/compiler.wasm").read_bytes(), common["workbench/engine.js"])
    return common


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--windows", type=Path)
    parser.add_argument("--linux", type=Path)
    parser.add_argument("--editor", type=Path)
    args = parser.parse_args()
    DEST.mkdir(parents=True, exist_ok=True)
    revision = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=ROOT, text=True).strip()
    common = contents(revision)
    packages = [editor(args.editor,common)] if args.editor else []
    for name in ("clockwing-language.pdf", "clockwing.pdf", "clockwing-routes.pdf", "clockwing-guard.pdf", "clockwing-timer.pdf", "clockwing-refinement.pdf", "clockwing-latches.pdf"):
        paper = DEST / name
        paper.write_bytes((ROOT / "output/pdf" / name).read_bytes())
        if common["workbench/" + name] != paper.read_bytes():
            raise RuntimeError(f"Workbench copy of {name} is stale")
        packages.append(paper)
    check_links(common)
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
