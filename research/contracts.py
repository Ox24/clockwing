"""Independent truth tables for all subsets of the four Thermal guarantees.

The primary result never depends on which satisfiable model Z3 chooses.
With --verify, Lean also checks every classification against its source.
"""
import argparse
import hashlib
from itertools import product
import json
import os
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
OUT = ROOT / "research/results/contracts.json"
THERMAL = ROOT / "paper/examples/complete.cw"
CONTEXTS = list(product(range(-40, 126), (0, 1)))
CLAUSES = ("hot", "cold", "hold", "remember")


def variants():
    lines = THERMAL.read_text(encoding="utf-8").splitlines(keepends=True)
    clauses = [i for i, line in enumerate(lines) if line.startswith("ensures ")]
    if len(clauses) != 4 or clauses != list(range(len(lines) - 4, len(lines))):
        raise ValueError("Expected the four guarantees at the end of the example")
    # Keep line numbers stable. This makes the first failing clause testable.
    for mask in range(16):
        contents = lines.copy()
        for bit, line in enumerate(clauses):
            if not (mask & (1 << bit)):
                contents[line] = "\n"
        yield "".join(contents), [x + 1 for x in clauses]


def model(mask, where, temperature, old):
    """Use three disjoint temperature intervals. Never evaluate Clockwing."""
    band = 0 if temperature >= 65 else 1 if temperature <= 55 else 2
    expected = (1, 0, old)[band]
    rows = ["status\tfan\tnext on"]
    accepted = []
    for new, fan in product((0, 1), repeat=2):
        if mask & (1 << band) and fan != expected:
            status = f"excluded at line {where[band]}"
        elif mask & 8 and new != fan:
            status = f"excluded at line {where[3]}"
        else:
            status = "program" if fan == new == expected else "permitted"
            accepted.append((fan, new))
        rows.append(f"{status}\t{fan}\t{new}")
    return "\n".join(rows), accepted


def inspect(mask, where, tables):
    outputs_open = state_open = permitted = 0
    if len(tables) != len(CONTEXTS):
        raise ValueError("Partial set of observations")
    for (temp, old), table in zip(CONTEXTS, tables):
        expected, allowed = model(mask, where, temp, old)
        if table != expected:
            raise ValueError(f"{mask=} {temp=} {old=}\n{table}\nexpected\n{expected}")
        outputs_open += len({f for f, _ in allowed}) > 1
        state_open += len(allowed) > 1
        permitted += len(allowed)
    # Independent cardinality calculation. The three temperature bands contain
    # 61, 96 and 9 values, with two prior states per value.
    fixed = sum(2 * n for b, n in enumerate((61, 96, 9)) if mask & (1 << b))
    choices = (664 - fixed) * (1 if mask & 8 else 2)
    if (outputs_open, state_open, permitted) != (
            332 - fixed, 332 - fixed if mask & 8 else 332, choices):
        raise ValueError("Counting argument disagrees with enumeration")
    return dict(mask=mask, clauses=[c for i, c in enumerate(CLAUSES) if mask & (1 << i)],
                permitted=permitted, contexts_with_output_choice=outputs_open,
                contexts_with_transition_choice=state_open)


def check_lean(scripts):
    """Batch only fresh scripts from the trusted CLI, sharing identical libraries."""
    prefix = None
    bodies = []
    expected = set()
    for name, script, source, unique in scripts:
        # FunctionTree also has a nested Scan namespace for its lexer.
        # Delimit the per-instance theorem by its checked opening and closing lines.
        start = "\nnamespace Scan\nopen ClockwingIR\n"
        end = "\n#print axioms correct\nend Scan\n"
        decision = "\nnamespace Determinacy\n"
        if any(script.count(m) != 1 for m in (start, end, decision)):
            raise ValueError("Unexpected proof boundaries")
        base, rest = script.split(start)
        code, rest = rest.split(end)
        extra, proof = rest.split(decision)
        if prefix is None:
            prefix = base + "\n" + extra
        if prefix != base + "\n" + extra:
            raise ValueError("Different proof libraries")
        # Validate the actual source bytes quoted in the proof, including blank lines.
        literal = proof.split("def source : List Nat := List.flatten ", 1)[1]
        chunks = json.loads(literal.split("\n]", 1)[0] + "]")
        if bytes(x for chunk in chunks for x in chunk) != source.encode("utf-8"):
            raise ValueError(f"Different source in {name}")
        bodies.append(f"\nnamespace {name}" + start + code + end + decision + proof + f"\nend {name}\n")
        required = ["Scan.shape", "Scan.layout", "Scan.bridge", "Scan.correct",
                    "Determinacy.parsed", "Determinacy.initial", "Determinacy.valid"]
        required += (["Determinacy.unique", "Determinacy.determined"] if unique
                     else ["Determinacy.witness", "Determinacy.alternatives"])
        expected.update(f"{name}.{key}" for key in required)
    task = prefix + "\nset_option Elab.async false\n" + "".join(bodies)
    r = subprocess.run(["lean", "--tstack=65536", "-j1", "--stdin"], input=task.encode(),
                       cwd=ROOT, capture_output=True, timeout=1800)
    log = (r.stdout + r.stderr).decode("utf-8", "replace")
    if r.returncode:
        raise RuntimeError(log[:4000] + "\n" + log[-2000:])
    for line in log.splitlines():
        if not line.strip():
            continue
        found = re.fullmatch(r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[(.*)\])", line.strip())
        if not found or found[2] and set(found[2].split(", ")) - {"propext", "Quot.sound", "Classical.choice"}:
            raise ValueError(f"Unexpected Lean output {line}")
        expected.discard(found[1])
    if expected:
        raise ValueError(f"Missing declarations {sorted(expected)}")
    print(f"Lean checked {len(scripts)} classifications against the exact source variants.")


def replay(kit, verify):
    path = ROOT if kit else ROOT / "target/release"
    cli = path / ("clockwing.exe" if os.name == "nt" else "clockwing")
    samples = list(variants())
    cmd = ["node", "research/relations.mjs"] + (["--kit"] if kit else [])
    browser = json.loads(subprocess.check_output(
        cmd, cwd=ROOT, input=json.dumps([s for s, _ in samples]).encode(), timeout=120))
    if len(browser) != 16:
        raise ValueError("Expected all subsets")
    results, proofs = [], []
    with TemporaryDirectory() as work:
        file = Path(work) / "subject.cw"

        def run(*args):
            data = subprocess.check_output([cli, "contract", file, *args], cwd=ROOT, timeout=120)
            return data.decode().replace("\r\n", "\n").rstrip() + "\n"

        for mask, ((source, lines), trial) in enumerate(zip(samples, browser)):
            row = inspect(mask, lines, trial["tables"])
            file.write_bytes(source.encode())
            for key, chosen, args in (
                    ("outputs", "contexts_with_output_choice", []),
                    ("state", "contexts_with_transition_choice", ["--state"])):
                unique = row[chosen] == 0
                finite = run(*args, "--finite")
                if finite.rstrip() != trial[key]:
                    raise ValueError("Different finite results on native and browser targets")
                label = "The contract determines" if unique else "The contract allows different"
                if not finite.startswith(label) or not run(*args).startswith(label):
                    raise ValueError(f"Wrong classification in {key}, mask {mask}")
                if unique and f"332 admitted contexts · {row['permitted']} permitted assignments" not in finite:
                    raise ValueError(f"Wrong count in {key}, mask {mask}")
                if verify:
                    proofs.append((f"Test{mask}{key}", run(*args, "--lean"), source, unique))
            results.append(row)
        # Negative control. A wrong rule restated as a contract is deterministic.
        changed = samples[0][0].replace("temp >= 65", "temp >= 64")
        changed += "ensures result(fan) == run\nensures result(on) == run\n"
        file.write_bytes(changed.encode())
        if not run("--state").startswith("The contract determines") or \
                "program\t1\t1" not in run("--case", "64,0"):
            raise ValueError("Expected the deterministic change to start cooling one degree early")
        if verify:
            proofs.append(("SelfReference", run("--state", "--lean"), changed, True))
    print("All 16 variants, 332 contexts each, 21,248 assignment rows and 32 classifications agree.", flush=True)
    if verify:
        check_lean(proofs)
    return dict(source_sha256=hashlib.sha256(THERMAL.read_bytes()).hexdigest(),
                contexts_per_variant=len(CONTEXTS), assignments_per_context=4,
                assignment_rows=4 * len(samples) * len(CONTEXTS), variants=results,
                negative_control=dict(temp=64, old=0, intended=[0, 0], actual=[1, 1],
                                      determines_transition=True))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--kit", action="store_true", help="Run in an extracted native release")
    parser.add_argument("--check", action="store_true", help="Compare with the published record")
    parser.add_argument("--verify", action="store_true", help="Replay all 33 Lean proofs")
    args = parser.parse_args()
    report = replay(args.kit, args.verify)
    if args.check:
        if report != json.loads(OUT.read_bytes()):
            raise SystemExit("Results differ from the published record")
    else:
        OUT.write_bytes((json.dumps(report, indent=2) + "\n").encode())
