"""Frozen, trusted path labels for the offline deployment editor."""
from pathlib import Path
import json

ROOT = Path(__file__).resolve().parents[1]
PROJECTS = ("control", "strict", "late", "complete")


def read(name):
    manifest = ROOT / f"systems/{name}.cws"
    text = manifest.read_bytes().decode("utf-8")
    files = {}
    for line in text.splitlines():
        row = line.split("#",1)[0].split()
        if row[:1] == ["run"]:
            for path in row[1:]:
                target = (manifest.parent/path).resolve()
                if not target.is_relative_to(ROOT) or target.suffix not in (".cw",".host"):
                    raise ValueError(f"{name} has unexpected file {path}")
                files[path]=target.read_bytes().decode("utf-8")
    return {"manifest":text,"files":files}


def asset():
    data = {n:read(n) for n in PROJECTS}
    return ("window.ClockwingProjects="+json.dumps(data)+";\n").encode("utf-8")
