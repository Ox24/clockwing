"""Recheck source or project, host and guest with the fixed Lean reader and proof.

Run from a trusted copy of Clockwing. Only source, profile and direct Wasm
are supplied by the controller author. The proof script is fixed here.
"""
import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
SCRIPT = ROOT / "tools/Review.lean"
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
CHECKS = {"code", "config", "safe", "verified", "encoded", "decoded", "feasible", "result", "invariants", "sharing"}
FILES = (("source", 65536), ("profile", 16384), ("binary", 65536))
# The kernel replays the full expansion and binary encoding. This limit
# concerns the offline check only. It never enters a deployment profile.
REVIEW_TIMEOUT = 1800


class Rejected(Exception):
    """The independent reader could not establish the requested statement."""


def cli_env():
    """Give child CLI processes the same Lean selection outside the kit.

    A test project or browser download has no lean-toolchain file and an
    Elan installation need not have a global default. Preserve explicit
    overrides. Never read a toolchain choice from the submitted project.
    """
    env = os.environ.copy()
    env.setdefault("ELAN_TOOLCHAIN", (ROOT / "lean-toolchain").read_text(encoding="utf-8").strip())
    return env


def prepare():
    # Build only the local Lean modules. There is no invocation of Cargo,
    # Clockwing, an SMT solver or a WebAssembly runtime.
    p = subprocess.run(["lake", "build", "FirstScan", "ReviewInput", "Intervals", "Clockwing.GuestState", "Clockwing.GuestSharing"], cwd=ROOT,
                       capture_output=True, timeout=600)
    if p.returncode:
        raise Rejected((p.stdout+p.stderr).decode("utf-8", "replace")[-2000:])


def run_lean(env, *, source=None, file=None, timeout):
    """Run the checker as the timed child. Lake would otherwise launch another
    process that could keep the output pipes open after the timeout on Windows.
    Use the project's toolchain, local modules and the standard library only.
    """
    if (source is None) == (file is None):
        raise ValueError("provide either a script or a file")
    query = subprocess.run(["lake", "env", "lean", "--print-prefix"], cwd=ROOT,
                           capture_output=True, timeout=60)
    if query.returncode:
        raise Rejected((query.stdout + query.stderr).decode("utf-8", "replace")[-2000:])
    prefix = Path(os.fsdecode(query.stdout).strip())
    lean = prefix / "bin" / ("lean.exe" if os.name == "nt" else "lean")
    if not prefix.is_absolute() or not lean.is_file():
        raise Rejected("could not locate the project's Lean executable")
    paths = [ROOT / ".lake/build/lib/lean", prefix / "lib/lean"]
    local = dict(env, LEAN_SYSROOT=str(prefix), LEAN_PATH=os.pathsep.join(map(str, paths)))
    return subprocess.run([lean, "--tstack=65536", "-j1", "--stdin" if file is None else str(file)],
                          input=source, cwd=ROOT, env=local, capture_output=True, timeout=timeout)


def load_file(path, limit):
    if not path.is_file():
        raise Rejected(f"expected a regular file at {path}")
    with path.open("rb") as f:
        data = f.read(limit+1)
    if not 0 < len(data) <= limit:
        raise Rejected(f"expected 1 to {limit} bytes for {path.name}")
    return data


def load_project(path):
    if path.is_symlink():
        raise Rejected("expected a regular manifest")
    raw = load_file(path, 16384)
    labels = []
    for line in raw.split(b"\n"):
        words = line.split(b"#", 1)[0].split()
        if not words:
            continue
        if (len(words) != 2 or words[0] != b"source"
                or not re.fullmatch(rb"[a-z][a-z0-9_]{0,47}\.cw", words[1])
                or re.fullmatch(rb"(con|aux|prn|nul|com[1-9]|lpt[1-9])\.cw", words[1])):
            raise Rejected("invalid source filename or manifest syntax")
        name = words[1].decode("ascii")
        if name in labels or len(labels) >= 16:
            raise Rejected("expected 1 to 16 distinct filenames")
        labels.append(name)
    if not labels:
        raise Rejected("empty project manifest")
    files = {}
    linked = bytearray()
    for name in labels:
        src = path.with_name(name)
        if src.is_symlink():
            raise Rejected(f"expected a regular file for {name}")
        files[name] = load_file(src, 65536)
        linked.extend(files[name] + b"\n")
        if len(linked) > 65536:
            raise Rejected("linked source exceeds 64 KiB")
    return bytes(linked), {"manifest": raw, **files}


def evidence(log, project=False):
    required = set(CHECKS)
    if project:
        required.update(("linked","structured","project"))
    limits = None
    sizes = None
    for line in log.splitlines():
        if not line.strip():
            continue
        if line.startswith("Read "):
            if not re.fullmatch(r"Read \d+ source, \d+ host and \d+ module bytes\.", line):
                raise Rejected("malformed byte counts")
            sizes = list(map(int, re.findall(r"\d+", line)))
            continue
        if re.fullmatch(r"\d+ instructions, \d+ cells, \d+ instances\.", line):
            continue
        if line.startswith("Candidate guest limits "):
            if not re.fullmatch(r"Candidate guest limits \d+ before, \d+ after, \d+ jointly\.", line):
                raise Rejected("malformed operation count")
            limits = list(map(int, re.findall(r"\d+", line)))
            continue
        m = re.fullmatch(r"'Review\.(\w+)' (?:does not depend on any axioms|depends on axioms: \[(.*)\])",line)
        if not m or m[1] not in required or (m[2] and set(m[2].split(", ")) - AXIOMS):
            raise Rejected(f"unexpected Lean output: {line[:260]}")
        required.remove(m[1])
    if required or limits is None or sizes is None:
        raise Rejected(f"incomplete proof log, missing {sorted(required)}")
    return sizes, limits


def load_source(path):
    if path.suffix == ".cwp":
        return load_project(path)
    return load_file(path, FILES[0][1]), {}


def freeze_project(work, extra, env):
    """Give Lean only the manifest and files frozen by load_project."""
    for i, (name, raw) in enumerate(extra.items(), -1):
        key = "CW_MANIFEST" if i < 0 else f"CW_UNIT_{i}"
        dest = Path(work) / key
        dest.write_bytes(raw)
        env[key] = str(dest.resolve())
        if i >= 0:
            env[f"CW_NAME_{i}"] = name


def review(task, profile, binary, example=None):
    source, extra = load_source(Path(task))
    data = {"source": source, "profile": load_file(Path(profile), FILES[1][1]),
            "binary": load_file(Path(binary), FILES[2][1])}
    env = os.environ.copy()
    env.pop("CW_EXAMPLE",None)
    if example is not None:
        if len(example) > 2048 or not re.fullmatch(r"[0-9]+(?:,-?[0-9]+)*", example):
            raise Rejected("expected an unsigned offset and comma-separated input integers")
        env["CW_EXAMPLE"] = example
    # Freeze the byte strings. The exact bytes used for each digest
    # go to Lean, even if a caller replaces a source file during the check.
    with tempfile.TemporaryDirectory() as work:
        for key, raw in data.items():
            dest = Path(work)/key
            dest.write_bytes(raw)
            env["CW_"+key.upper()] = str(dest.resolve())
        if extra:
            freeze_project(work, extra, env)
            script = SCRIPT.read_bytes() + b"\n" + (ROOT / "tools/ReviewProject.lean.inc").read_bytes()
            p = run_lean(env, source=script, timeout=REVIEW_TIMEOUT)
        else:
            p = run_lean(env, file=SCRIPT, timeout=REVIEW_TIMEOUT)
    log = (p.stdout+p.stderr).decode("utf-8","replace")
    if p.returncode:
        errors = [line for line in log.splitlines() if "error:" in line]
        head = errors[0] if errors else log.strip().split("\n")[0]
        if "decide" in head and "FirstScan" in log:
            head += "\nCheck the sample at initialization. Use --example OFFSET,VALUE,... for a different witness."
        raise Rejected(head[:500]+"\n"+log[:1050])
    sizes, limits = evidence(log, bool(extra))
    if sizes != list(map(len,data.values())):
        raise Rejected("read sizes disagree with the supplied data")
    data.update(extra)
    return {"sha256":{k:sha256(v).hexdigest() for k,v in data.items()},
            "sizes":{k:len(v) for k,v in data.items()},
            "opcodes":dict(zip(("begin","finish","joint"),limits,strict=True)),
            "sample":example if example else "offset 0, nearest input values to zero",
            "state_theorem":"Review.invariants",
            "sharing_theorem":"Review.sharing",
            "theorem":"Review.project" if extra else "Review.result"}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("task",type=Path)
    parser.add_argument("profile",type=Path)
    parser.add_argument("binary",type=Path)
    parser.add_argument("--example",help="snapshot offset in microseconds followed by input values in declaration order, e.g. 0,1,-2")
    parser.add_argument("--json",action="store_true",help="report digests, byte counts and guest limits for a successful check")
    args = parser.parse_args()
    try:
        prepare()
        report = review(args.task,args.profile,args.binary,args.example)
    except subprocess.TimeoutExpired as e:
        sys.exit(f"NOT VERIFIED\nOffline proof check exceeded {e.timeout} seconds. "
                 "No result was established. Retry with fewer simultaneous checks.")
    except (OSError,Rejected) as e:
        sys.exit(f"NOT VERIFIED\n{e}")
    if args.json:
        print(json.dumps(report,indent=2))
    else:
        print("Lean checked the source, host assumptions, initial witness and direct WebAssembly file.")
        print("Review.sharing connects the original operations to the verified guest and its service bound.")
        print("Review.invariants covers declared state invariants in the decoded guest across every finite call history.")
        if report["theorem"] == "Review.project":
            print("Review.project includes the ordered manifest, every source file and the link.")
        for k,digest in report["sha256"].items():
            print(f"{k:7} {report['sizes'][k]:5} bytes  {digest}")
        print("Guest opcodes up to {begin} before, {finish} after, {joint} jointly.".format(**report["opcodes"]))
        print("Scope is the closed guest model. Time depends on the declared host bounds.")


if __name__ == "__main__":
    main()
