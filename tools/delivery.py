"""Check portable delivery proofs in one Lean process.

The shared proof prefix must be byte-identical across all instances.
Only generated scripts go into this batch. The CLI's --check mode is the
entry point for verifying an untrusted download.
"""
import json
from tracking import assemble, device_proof
from pathlib import Path
import re
import subprocess

MARK = b"/- Clockwing instance follows. -/"
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
REQUIRED = {"same_listing", "table", "verified", "exact_bytes", "parsed", "counts",
            "paired", "limits", "artifact", "transfer", "service", "screen", "head", "price",
            "reachable", "reachable_limits", "maximum", "simultaneous", "saturated"}


def literal(proof):
    value = proof.split(b"def published : List Nat := List.flatten ", 1)[1]
    chunks = json.loads(value.split(b"\ntheorem exact_bytes", 1)[0])
    return bytes(byte for chunk in chunks for byte in chunk)


def quoted(script, name):
    marker = f"def {name} : List Nat := List.flatten ".encode()
    if script.count(marker) != 1:
        raise ValueError(f"missing or ambiguous {name} literal")
    values = json.loads(script.split(marker)[1].split(b"\n]", 1)[0] + b"]")
    return bytes(byte for chunk in values for byte in chunk)


def check_batch(scripts):
    prefix = None
    parts, checks = [], []
    for name, script, binary in scripts:
        if script.count(MARK) != 1:
            raise RuntimeError(f"Ambiguous proof boundary for {name}")
        before, instance = script.split(MARK)
        if prefix is None:
            prefix = before
        if before != prefix or literal(instance) != binary:
            raise RuntimeError(f"Inconsistent proof library or raw byte claim for {name}")
        ns = f"Task{len(parts)}"
        parts.append(b"namespace " + ns.encode() + b"\n" + instance + b"\nend " + ns.encode() + b"\n")
        checks.append((name, ns))
    if not parts:
        raise ValueError("No controllers to check")
    result = subprocess.run(["lean", "--tstack=65536", "--stdin"], input=prefix + b"".join(parts),
                            capture_output=True, timeout=1800)
    log = (result.stdout + result.stderr).decode("utf-8", "replace")
    if result.returncode:
        raise RuntimeError(log[:4000] + "\n" + log[-2000:])
    names = set()
    for line in log.splitlines():
        if not line.strip():
            continue
        found = re.fullmatch(r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[(.*)\])", line.strip())
        if not found or found[2] and set(found[2].split(", ")) - AXIOMS:
            raise RuntimeError(f"Unexpected Lean output {line}")
        names.add(found[1])
    for name, ns in checks:
        keys = REQUIRED | ({"quote"} if Path(name).stem == "diverter" else set())
        if not all(ns + ".Delivery." + theorem in names for theorem in keys):
            raise RuntimeError(f"Missing delivery theorem for {name}")
        for theorem in ["Scan.correct", "Scan.layout", "Instance.image_matches", "Instance.deadline", "Instance.ceiling",
                        "Origin.expansion", "Origin.configuration", "Origin.cells", "Origin.budgets",
                        "Origin.separate", "Origin.schedule", "Origin.from_source"]:
            if ns + "." + theorem not in names:
                raise RuntimeError(f"Missing {theorem} for {name}")
        if Path(name).stem == "rank":
            for theorem in ["Tracking.labels","ClockwingLabels.optimal","ClockwingRegister.seven",
                            "ClockwingRank.playback","ClockwingRank.tracks","Tracking.device",
                            "Tracking.contract","Tracking.unchanged","Tracking.fallback",
                            "ClockwingObservation.projected","ClockwingObservation.attainable"]:
                if ns + "." + theorem not in names:
                    raise RuntimeError(f"Missing diagnostic guarantee {theorem}")
        print(f"{name} · Lean checked source, profile, file, full transfer and simultaneous maxima")
    return len(checks)


def generate(cli, out, verify):
    entries = []
    for group in ("examples", "networks", "timed", "devices", "blocks"):
        for src in sorted(Path(group).glob("*.cw")):
            folder = (out if group == "examples" else out / group) / src.stem
            host = src.with_suffix(".host")
            if not host.exists():
                host = Path("profiles/pac.host" if src.stem == "diverter" else "profiles/local.host")
            binary = folder / "direct.wasm"
            proof = subprocess.check_output([cli, "refine", src, host, binary, "--lean"]).replace(b"\r\n", b"\n")
            if literal(proof) != binary.read_bytes():
                raise RuntimeError(f"Proof does not quote {binary}")
            (folder / "Delivery.lean").write_bytes(proof)
            legacy = proof
            proof = subprocess.check_output([cli, "attest", src, host, binary, "--lean"]).replace(b"\r\n", b"\n")
            front = subprocess.check_output([cli, "expand", src, host, "--lean"]).replace(b"\r\n", b"\n")
            if literal(proof) != binary.read_bytes() or b"#print axioms from_source" not in proof:
                raise RuntimeError(f"Wrong artifact in source claim for {src}")
            for script in (front, proof):
                if quoted(script, "source") != src.read_bytes() or quoted(script, "profile") != host.read_bytes():
                    raise RuntimeError(f"Source or profile changed in the certificate for {src}")
            (folder / "Origin.lean").write_bytes(proof)
            (folder / "Expansion.lean").write_bytes(front)
            if src.stem == "diverter":
                quote = subprocess.check_output(
                    [cli, "price", src, host, "3", "2", "8000", "3300", "--lean"]).replace(b"\r\n", b"\n")
                if not quote.startswith(legacy) or b"#print axioms quote" not in quote:
                    raise RuntimeError("The quote does not extend the delivery proof")
                (folder / "Quote.lean").write_bytes(quote)
                proof += quote[len(legacy):]
            if src.stem == "rank":
                proof = assemble(proof, device_proof(cli))
                (folder / "Tracking.lean").write_bytes(proof)
            entries.append((str(src), proof, binary.read_bytes()))
    if verify:
        print(f"Checking {len(entries)} controller artifacts with Lean", flush=True)
        check_batch(entries)
