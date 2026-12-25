"""Catch old generated proofs and browser compilers before publication.

A local consistency check only. A writer who can change the working
directory can change this record too. The tagged sources, proof checkers
and independent rebuild still have to be checked separately.
"""
from hashlib import sha256
import json

FIXED = ("Cargo.toml", "Cargo.lock", "kernel/Cargo.toml", "lakefile.toml", "lean-toolchain")
TREES = ("src", "kernel/src", "proofs", "examples", "blocks", "timed", "devices",
         "networks", "systems", "events", "programs", "profiles", "traces", "projects/trend")
TOOLS = ("build.py", "toolchain.py", "build_record.py", "devices.py", "systems.py",
         "programs.py", "delivery.py", "trend.py", "inspect_wasm.mjs")
RECORD = "dist/build-record.json"
REBUILD = "Rebuild with python tools/build.py --arm."


def inputs(root):
    paths = [root / name for name in FIXED]
    paths.extend(root / "tools" / name for name in TOOLS)
    for name in TREES:
        folder = root / name
        for path in folder.rglob("*"):
            if not path.is_file() or path.suffix in (".md", ".pyc"):
                continue
            if any(part in ("__pycache__", "generated", "target") for part in path.relative_to(folder).parts):
                continue
            paths.append(path)
    return hashes(root, paths)


def products(root):
    paths = [root / "site/compiler.wasm", root / "site/examples.json"]
    # Leave unrelated files and both site assemblies out of the comparison.
    # This includes the proofs shared by the public and offline sites.
    for folder in (root / "dist").iterdir():
        if not folder.is_dir() or folder.name in ("offline", "public") or folder.name.startswith("release"):
            continue
        paths.extend(p for p in folder.rglob("*") if p.is_file() and p.suffix in (".wasm", ".lean"))
    return hashes(root, paths)


def hashes(root, paths):
    return {p.relative_to(root).as_posix(): sha256(p.read_bytes()).hexdigest() for p in sorted(paths)}


def require_same(old, new):
    changed = sorted(name for name in old.keys() | new.keys() if old.get(name) != new.get(name))
    if changed:
        raise RuntimeError(f"Stale build ({len(changed)} changes, first {changed[0]}). {REBUILD}")


def begin(root):
    path = root / RECORD
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text('{"complete":false}\n', encoding="ascii")
    return inputs(root)


def finish(root, before):
    require_same(before, inputs(root))
    result = dict(complete=True, inputs=before, products=products(root))
    (root / RECORD).write_bytes((json.dumps(result, indent=2, sort_keys=True) + "\n").encode())


def check(root):
    try:
        record = json.loads((root / RECORD).read_bytes())
        if not isinstance(record, dict) or record.get("complete") is not True:
            raise ValueError("incomplete")
        for key in ("inputs","products"):
            if not isinstance(record.get(key),dict):
                raise ValueError(key)
        require_same(record["inputs"], inputs(root))
        require_same(record["products"], products(root))
    except (OSError, ValueError) as err:
        raise RuntimeError(f"Missing or incomplete build record. {REBUILD}") from err
