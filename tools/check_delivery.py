"""Check the direct backend against an independent modular Lean build.

Run lake build and python tools/build.py first. Only the local compiler's
output is used for Lean input. The changed proofs below are negative
controls created here. No user-supplied scripts are executed.
"""
from argparse import ArgumentParser
import os
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

from delivery import AXIOMS, MARK, REQUIRED, literal

ROOT = Path(__file__).resolve().parents[1]
CLI = ROOT / "target/release" / ("clockwing.exe" if os.name == "nt" else "clockwing")
SRC, HOST = "examples/diverter.cw", "profiles/pac.host"
FOLDER = ROOT / "dist/diverter"
DATA = FOLDER / "direct.wasm"
OFFER = ["price", SRC, HOST, "3", "2", "8000", "3300"]


def require(test, diagnostic):
    if not test:
        raise AssertionError(diagnostic)


def cli(*args, rejected=""):
    p = subprocess.run([CLI, *args], capture_output=True, timeout=300)
    log = (p.stdout + p.stderr).decode("utf-8", "replace")
    if rejected:
        require(p.returncode and rejected in log, (args, log[:600]))
        return log
    require(p.returncode == 0, (args, log[-1000:]))
    return p.stdout


def instance(script):
    require(script.count(MARK) == 1, "proof boundary")
    return "import Clockwing\n" + script.split(MARK)[1].decode("utf-8")


def lean(source, errors=(), keys=()):
    path = ROOT / ".lake/build/lib/lean"
    require((path / "Clockwing.olean").is_file(), "run lake build first")
    result = subprocess.run(["lean", "-j1", "--tstack=65536", "--stdin"], input=source.encode(),
                            capture_output=True, timeout=600, env=dict(os.environ, LEAN_PATH=str(path)))
    log = (result.stdout + result.stderr).decode("utf-8", "replace")
    if errors:
        require(result.returncode == 1, log[-1000:])
        for term in errors:
            number = source[:source.index(term)].count("\n") + 1
            require(re.search(rf":{number}:\d+: error:", log), (term, log[-1600:]))
        return log
    require(result.returncode == 0, log[:1200] + log[-1200:])
    names = set()
    for line in log.splitlines():
        if line.strip():
            match = re.fullmatch(r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[(.*)\])",
                                 line.strip())
            require(match and not (match[2] and set(match[2].split(", ")) - AXIOMS), line)
            names.add(match[1])
    require(all("Delivery." + k in names for k in keys), sorted(names))
    return names


def check_case(work, source, tight):
    src = work / "test.cw"
    binary = work / "test.wasm"
    src.write_bytes(source.encode())
    host = "profiles/local.host"
    binary.write_bytes(cli("wasm", src, host))
    script = cli("refine", src, host, binary, "--lean")
    require(literal(script) == binary.read_bytes(), "compiler recited different bytes")
    keys = REQUIRED if tight else REQUIRED - {"maximum", "simultaneous", "saturated"}
    names = lean(instance(script), keys=keys)
    for k in ("maximum", "simultaneous", "saturated"):
        require(("Delivery." + k in names) == tight, k)


def check(full):
    os.chdir(ROOT)
    data = DATA.read_bytes()
    proof = cli("refine", SRC, HOST, DATA, "--lean")
    quote = cli(*OFFER, "--lean")
    require(proof == (FOLDER / "Delivery.lean").read_bytes() and
            quote == (FOLDER / "Quote.lean").read_bytes() and quote.startswith(proof)
            and literal(quote) == data, "stale proof, rebuild the examples")
    clean = instance(quote)
    lean(clean, keys=REQUIRED | {"quote"})
    print("Modular proof matches the generated application and quote", flush=True)
    with TemporaryDirectory() as folder:
        work = Path(folder)
        extra = work / "extra.lean"
        extra.write_bytes(proof + b'#eval IO.println "UNEXPECTED-CALL"\n')
        for args in (["refine", SRC, HOST, DATA], OFFER):
            log = cli(*args, "--check", extra, rejected="No supplied proof text was run.")
            require("UNEXPECTED-CALL" not in log, "supplied script was evaluated")
        bad = work / "changed.wasm"
        needle, replacement = bytes.fromhex("42 b4 01 56"), bytes.fromhex("42 b3 01 56")
        require(data.count(needle) == 1, "deadline literal has moved")
        index = data.index(needle) + 1
        for label, offset in [("deadline", index), ("table", len(data) - 1)]:
            changed = bytearray(data)
            if label == "deadline":
                changed[:] = data.replace(needle, replacement)
            else:
                changed[offset] ^= 1
            require(sum(a != b for a, b in zip(data, changed)) == 1, label)
            bad.write_bytes(changed)
            cli("refine", SRC, HOST, bad, rejected=f"at byte {offset} (zero based)")
            script = cli("refine", SRC, HOST, bad, "--lean")
            require(literal(script) == changed, "claim silently substituted the original file")
            broken = instance(script).split("theorem counts :")[0] + "\nend Delivery\n"
            lean(broken, errors=["theorem exact_bytes", "theorem parsed"])
            print(f"Both directions reject the changed {label} at byte {offset}", flush=True)
        for body in (data[:-1], data + b"\x00"):
            bad.write_bytes(body)
            cli("refine", SRC, HOST, bad, rejected="differs")
        bad.write_bytes(bytes(65537))
        cli("refine", SRC, HOST, bad, rejected="exceeds 65536")
        lie = clean.split("theorem limits :")[0].replace("joint plan = 167", "joint plan = 166")
        lean(lie + "\nend Delivery\n", errors=["theorem paired"])
        lie = clean.replace("148 67 215 100 := by", "148 67 215 101 := by")
        require(lie != clean, "no quote")
        lean(lie, errors=["· decide\n\n#print axioms quote"])
        print("Rejected the smaller count, larger price and mismatched proof text", flush=True)
        check_case(work, """task NoSeed period 2000 deadline 1000 fresh 1000
input positive : int[1, 1000] at 1
output value : int[-1000, 0] at 117 fallback -1
requires positive == 491
write value = 0 - positive
ensures result(value) < 0
""", False)
        print("Proved unaligned signed I/O without claiming an unattained witness", flush=True)
        if full:
            source = """task Full period 10000 deadline 10000 fresh 10000
output out : int[-2147483648,2147483647] at 124 fallback -1
"""
            source += "".join(f"let v{i} = {i-200}\n" for i in range(255)) + "write out = v254\n"
            check_case(work, source, True)
            print("Checked the complete proof at 256 slots", flush=True)


if __name__ == "__main__":
    parser = ArgumentParser()
    parser.add_argument("--full", action="store_true", help="include the full 256-slot table")
    check(parser.parse_args().full)
