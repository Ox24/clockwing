"""Negative controls. Requires a built CLI and both proof checkers."""
import argparse
import os
from pathlib import Path
import subprocess
import tempfile


def execute(args, success=True):
    p = subprocess.run(args, capture_output=True, timeout=60)
    if success != (p.returncode == 0):
        raise AssertionError((args, p.returncode, p.stdout[-1000:], p.stderr[-500:]))
    return (p.stdout + p.stderr).decode("utf-8").replace("\r\n", "\n")


def replace(text, old, new):
    assert old in text
    return text.replace(old, new, 1)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--debug", action="store_true")
    args = parser.parse_args()
    version = "debug" if args.debug else "release"
    exe = str(Path(f"target/{version}/clockwing" + (".exe" if os.name == "nt" else "")).resolve())

    with tempfile.TemporaryDirectory() as work:
        root = Path(work)
        def lean(text, passed, matches=None):
            path = root / "Candidate.lean"
            path.write_bytes(text.encode())
            report = execute(["lean", str(path)], passed)
            if matches and matches not in report:
                raise AssertionError(report[:700])
            if passed:
                assert "sorry" not in report and "warning:" not in report

        def smt(program):
            path = root / "query.smt2"
            path.write_bytes(execute([exe, "smt", str(program)]).encode())
            return execute(["z3", "-T:20", str(path)]).split()

        src = Path("examples/limit.cw")
        host = "profiles/local.host"
        assert "obligations checked" in execute([exe, "verify", str(src), host])
        scan = execute([exe, "vc", str(src)])
        lean(scan, True)
        lean(replace(scan, ".binary .min 2 5", ".binary .max 2 5"), False, "error:")
        lean(replace(scan, ".write 0 6", ".write 0 100"), False, "error:")
        print("Rejected changed operator and forward register reference")

        bad = root / "Bad.cw"
        bad.write_bytes(replace(src.read_text(), "ensures low <= result(command)",
                                "ensures low < result(command)").encode())
        assert smt(src) == ["sat", "unsat"]
        assert smt(bad) == ["sat", "sat"]
        assert "counterexample" in execute([exe, "verify", str(bad), host], False)
        lean(execute([exe, "vc", str(bad)]), False, "error:")
        print("Lean failed and Z3 found a witness for an overstrong postcondition")

        bad.write_bytes(replace(src.read_text(), "requires low <= high", "requires false").encode())
        assert smt(bad) == ["unsat", "unsat"]
        assert "empty precondition" in execute([exe, "verify", str(bad), host], False)
        print("Detected vacuity before interpreting the second SMT result")

        t = execute([exe, "lean", "examples/diverter.cw", "profiles/pac.host"])
        lean(t, True)
        lean(t.replace("≤ 180 :=", "≤ 73 :=").replace("10 180 (by rw", "10 73 (by rw"), False, "error:")
        lean(replace(t, "r ≤ 103 :=", "r ≤ 104 :="), False, "error:")
        lean(replace(t, "program.length = 17", "program.length = 16"), False, "error:")
        print("Rejected 73 us deadline, 104 us skew frontier and shortened listing count")

        source = Path("examples/diverter.cw").read_text()
        bad.write_bytes(replace(source,"assert !open || (ready && !blocked)", "assert !open").encode())
        trace = execute([exe, "prove", str(bad)], False)
        assert "[[1, 1, 0], [1, 1, 0]]" in trace
        print("Reproduced the shortest two-scan assertion counterexample")


if __name__ == "__main__":
    main()
