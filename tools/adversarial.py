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
            report = execute(["lean", "--tstack=65536", str(path)], passed)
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
        lean(replace(scan, ".write 0 6", ".write 4 6"), False, "error:")
        lean(replace(scan, ".write 0 6 (-2000) (2000) false (0)",
                     ".write 0 6 (-2000) (2000) false (1)"), False, "error:")
        lean(replace(scan, ".input 8 (-100) (2000)", ".input 126 (-100) (2000)"), False, "error:")
        print("Rejected a redirected output, changed fallback and truncated input port")

        bad = root / "Bad.cw"
        bad.write_bytes(replace(src.read_text(), "ensures low <= result(command)",
                                "ensures low < result(command)").encode())
        assert smt(src) == ["sat", "unsat"]
        assert smt(bad) == ["sat", "sat"]
        diagnostic = execute([exe, "verify", str(bad), host], False)
        assert all(w in diagnostic for w in ["counterexample","input_request","output_command","check_line_9 0"])
        lean(execute([exe, "vc", str(bad)]), False, "error:")
        print("Lean failed and Z3 found a witness for an overstrong postcondition")

        bad.write_bytes(replace(src.read_text(), "requires low <= high", "requires false").encode())
        assert smt(bad) == ["unsat", "unsat"]
        assert "empty precondition" in execute([exe, "verify", str(bad), host], False)
        bad.write_bytes(b"""task Stuck period 1000 deadline 1000 fresh 1000
state armed : bool = false
output lamp : bool at 0 fallback false
requires armed
next armed = true
write lamp = armed
""")
        # A true old state is in range but cannot be reached from false.
        assert smt(bad) == ["unsat", "unsat"]
        assert "at initialization" in execute([exe,"verify",str(bad),host],False)
        print("Detected vacuity before interpreting the second SMT result")

        original=Path("programs/varint.cw").read_text(encoding="utf-8")
        bad.write_bytes(original.replace("limit 2","limit 1").encode())
        diagnostic=execute([exe,"verify",str(bad),host],False)
        assert all(w in diagnostic for w in ["counterexample","input_value","output_result.bytes[0]","check_line_"])
        import re
        assert "loop still active after 1 iteration" in diagnostic
        expr=re.search(r"Reproduce from initialization with (encode\(\d+\))",diagnostic)
        assert expr and "failed" in execute([exe,"eval",str(bad),expr.group(1)],False)
        assert "encode(16384)" in execute([exe,"explore",str(bad)],False)
        bad.write_bytes(b"""fn fail(xs: [u8; 3]) -> u8 {
            for x in xs { assert x > 0; }
            return xs[0];
        }
        entry fail deadline 300us fallback 0;
        """)
        diagnostic=execute([exe,"verify",str(bad),host],False)
        assert "input_xs[1]" in diagnostic and "check_line_2.slot" in diagnostic
        print("Explained a short loop bound and repeated checks over array elements")

        t = execute([exe, "lean", "examples/diverter.cw", "profiles/pac.host"])
        lean(t, True)
        lean(t.replace("≤ 180 :=", "≤ 73 :=").replace("10 180 (by rw", "10 73 (by rw"), False, "error:")
        lean(replace(t, "r ≤ 103 :=", "r ≤ 104 :="), False, "error:")
        lean(replace(t, "↔ n ≤ 70 :=", "↔ n ≤ 71 :="), False, "error:")
        lean(replace(t, "program.length = 17", "program.length = 16"), False, "error:")
        lean(replace(t, "[827742019, 1000, 180,", "[827742019, 1000, 181,"), False, "error:")
        lean(replace(t, ".old 0 (0) (1) (0)", ".old 0 (0) (1) (1)"), False, "error:")
        print("Rejected a changed object phase and initial state")
        print("Rejected 73 us deadline, 104 us skew, 71-slot ceiling and shortened listing")

        timed = execute([exe, "lean", "timed/settle.cw", host])
        lean(timed, True, "BlocksInstance.transfer2")
        # Change the expression but leave the slots, layout and image intact.
        lean(replace(timed, "n*p + u - origin ≥ d", "n*p + u - origin > d"), False, "error:")
        lean(replace(timed, "10 ≤ 10 ∧ 10 < 180", "11 ≤ 10 ∧ 10 < 180"), False, "error:")
        lean(replace(timed, "edgeTemplate false 26 15 3", "edgeTemplate true 26 15 3"), False, "error:")
        lean(replace(timed, "1000 10 2000 3 ∧", "1000 10 2000 2 ∧"), False, "error:")
        lean(replace(timed, "3115 ≤ 3115", "3115 ≤ 3114"), False, "error:")
        lean(replace(timed, "↔ target ≤ 2000", "↔ target ≤ 2001"), False, "error:")
        lean(replace(timed, "u 0 + 3115 :=", "u 0 + 3114 :="), False, "error:")
        print("Rejected changed timer arithmetic, jitter, polarity, cap and response witnesses")
        route = execute([exe, "route", "timed/warm.route", "--lean"])
        lean(route, True, "RouteCertificate.lookback1")
        lean(replace(route, "def depth1 : Nat := 3", "def depth1 : Nat := 2"), False, "error:")
        lean(replace(route, "0, 2000, 3⟩]", "0, 2000, 2⟩]"), False, "error:")
        print("Rejected shortened timer history and changed summary")

        module = Path("dist/diverter/Module.lean").read_text(encoding="utf-8")
        lean(replace(module, "published : List Nat := List.flatten [[0,97",
                     "published : List Nat := List.flatten [[0,98"),
             False, "error:")
        lean(replace(module, "x + y ≤ 174", "x + y ≤ 173"), False, "error:")
        lean(replace(module, "(.atom 32 [0])", "(.atom 3 [64])"), False, "error:")
        print("Rejected a changed Wasm byte, a shorter scan bound and a forbidden opcode")

        source = Path("examples/diverter.cw").read_text()
        bad.write_bytes(replace(source,"assert !open || (ready && !blocked)", "assert !open").encode())
        trace = execute([exe, "prove", str(bad)], False)
        assert "[[1, 1, 0], [1, 1, 0]]" in trace
        print("Reproduced the shortest two-scan assertion counterexample")


if __name__ == "__main__":
    main()
