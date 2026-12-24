"""Recheck the conversion between flattened formulas and the IR interpreter.

Only the trusted local compiler's own output is passed to Lean. The check
below does not depend on solving any of the programs' obligations.
"""
import argparse
import json
import os
from pathlib import Path
import subprocess

ROOT = Path(__file__).resolve().parents[1]
NAME = "clockwing.exe" if os.name == "nt" else "clockwing"


def cases():
    for folder in ("examples", "networks", "timed", "devices", "blocks"):
        yield from sorted((ROOT / folder).glob("*.cw"))
    programs = json.loads((ROOT / "programs/examples.json").read_bytes())
    for name, metadata in programs.items():
        if not metadata.get("library"):
            yield ROOT / "programs" / (name+".cw")


def part(cli, source):
    certificate = subprocess.check_output([cli, "vc", source], cwd=ROOT, timeout=30)
    text = certificate.replace(b"\r\n", b"\n").decode()
    start = text.index("namespace Scan\n")
    stop = text.index("\ntheorem correct (image state", start)
    body = text[start:stop] + "\n#print axioms bridge\nend Scan\n"
    assert body.count("theorem bridge ") == body.count("def contract ") == 1
    return body


def run(cli):
    units = {path: part(cli, path) for path in cases()}
    header = (ROOT / "proofs/IR.lean").read_text(encoding="utf-8")+"\nset_option Elab.async false\n"
    texts = []
    expected = []
    for i, body in enumerate(units.values()):
        texts.append(f"namespace Test{i}\n{body}\nend Test{i}\n")
        expected.extend(f"'Test{i}.Scan.{name}' does not depend on any axioms"
                        for name in ("layout","bridge"))

    def check(code):
        proc = subprocess.run(["lean","--tstack=65536","-j1","--stdin"], cwd=ROOT, capture_output=True,
                              input=(header+code).encode(),timeout=600)
        return proc.returncode, (proc.stdout+proc.stderr).decode("utf-8","replace")

    status, log = check("".join(texts))
    assert status == 0 and log.splitlines() == expected, log[:1500]
    print(f"Checked {len(units)} formula and layout pairs without axioms.",flush=True)
    # An upper bound changed by one unit can still be mathematically
    # sufficient. The bridge must reject even that change to the formula.
    body = units[ROOT/"programs/segments.cw"]
    head, formula = body.split("def contract ",1)
    changed = formula.replace("2147483647)", "2147483646)", 1)
    assert changed != formula
    # No axiom report for a deliberately broken declaration. Lean's
    # diagnostic recovery inserts a placeholder after a failed proof.
    broken = changed.replace("#print axioms bridge","")
    status, log = check(head+"def contract "+broken)
    assert status != 0 and "error: tactic 'rfl' failed" in log, log[:900]
    assert "sorryAx" not in log and "depends on axioms:" not in log, log[-500:]
    print("A changed scalar bound failed the conversion check.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--kit",action="store_true",help="use the compiler in the native archive")
    run(ROOT / ("" if parser.parse_args().kit else "target/release") / NAME)
