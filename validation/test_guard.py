"""Mutation tests for the independent output guard.

Every modified design retains the interface and is sent through synthesis.
Each mutation must admit a concrete register-transition counterexample.
"""
import subprocess
import unittest
import z3 as z

from guard import (ROOT, Contract, Disagreement, INPUTS, REGS, obligations,
                   relation, validate, variables, yosys)

BASE = ROOT/"dist/diverter"
RTL = (BASE/"guard.v").read_bytes()
TIMING = (BASE/"Timing.lean").read_bytes()
MUTATIONS = [
    ("phase", b"FIRST = 32'd820", b"FIRST = 32'd821"),
    ("period", b"LAST = 32'd999", b"LAST = 32'd998"),
    ("cutoff", b"tick > CUTOFF", b"tick >= CUTOFF"),
    ("handoff", b"DUE = 32'd74", b"DUE = 32'd75"),
    ("stale", b"sample_age > MAX_AGE", b"sample_age >= MAX_AGE"),
    ("age wrap", b"sample_age > MAX_AGE", b"(sample_age + 32'd74) > 32'd420"),
    ("duplicate", b"if (saved) verdict = DUPLICATE", b"if (saved && !health) verdict = DUPLICATE"),
    ("job", b"offer_job != job", b"offer_job[15:0] != job[15:0]"),
    ("session", b"offer_session != session", b"offer_session[3:0] != session[3:0]"),
    ("rearm", b"arm_session <= session", b"arm_session < session"),
    ("wrap", b"job == 32'hffffffff", b"job == 32'hfffffffe"),
    ("status", b"offer_status != 0", b"offer_status > 1"),
    ("type", b"offer_data[7:0] <= 8'd1", b"offer_data[7:0] <= 8'd2"),
    ("padding", b"offer_data & PAD", b"offer_data & PAD & {1'b0, {1023{1'b1}}}"),
    ("silence", b"tick == DUE && !saved", b"tick == DUE && !saved && job != 2"),
    ("hold instead of fallback", b"staged <= 0;\n        visible <= FALLBACK;",
                                   b"staged <= 0;\n        visible <= visible;"),
    ("data bit", b"visible <= staged;", b"visible <= staged ^ 1024'd1;"),
    ("early publish", b"staged <= offer_data;", b"visible <= offer_data; staged <= offer_data;"),
    ("health", b"if (!health) verdict", b"if (!health && tick==0) verdict"),
    ("latch", b"else if (!arm && cause != OK)", b"else if (!arm && cause != OK && job != 1)"),
    ("fallback bit", b"00000100;", b"00000101;"),
]


def edit(data,old,new):
    if data.count(old)!=1:
        raise ValueError(f"mutation point is not unique {old!r}")
    return data.replace(old,new)


class TestOutputGuard(unittest.TestCase):
    def test_changed_logic(self):
        for name,old,new in MUTATIONS:
            with self.subTest(name=name), self.assertRaises(Disagreement):
                validate(edit(RTL,old,new),TIMING)

    def test_signed_comparison(self):
        base = ROOT/"dist/limit"
        rtl = (base/"guard.v").read_bytes()
        mutant = edit(rtl, b">= $signed(32'hfffff830)", b">= $signed(32'hfffff831)")
        with self.assertRaises(Disagreement):
            validate(mutant, (base/"Timing.lean").read_bytes())

    def test_properties_alone_find_counterexamples(self):
        # Bypass the comparison with the complete next-state reference.
        # Even with no spec() these queries must reject damaged circuits.
        for mutation,claim in [("early publish","hold"),("data bit","publication"),
                               ("silence","missing"),("health","health"),
                               ("session","origin"),("rearm","rearm"),
                               ("cutoff","window"),("hold instead of fallback","preservation"),
                               ("fallback bit","reset")]:
            with self.subTest(mutation=mutation,claim=claim):
                old,new = next((o,n) for name,o,n in MUTATIONS if mutation==name)
                data = yosys(edit(RTL,old,new))
                before,after = variables("before_",REGS|INPUTS),variables("after_",REGS)
                s=z.Solver()
                s.set(timeout=30_000)
                s.add(relation(data,before,after))
                failure=obligations(Contract(TIMING),before,after)[claim]
                self.assertEqual(s.check(failure),z.sat)

    def test_wrong_clock(self):
        with self.assertRaisesRegex(ValueError,"same rising edge"):
            validate(edit(RTL,b"posedge clk",b"negedge clk"),TIMING)

    def test_mismatched_checked_reference(self):
        with self.assertRaises(Disagreement):
            validate(RTL,(ROOT/"dist/thermal/Timing.lean").read_bytes())

    def test_overoptimistic_bound(self):
        original=(BASE/"Guard.lean").read_bytes()
        for old,new in [(b"64 = 20 + 10 + Instance.program.length",b"63 = 20 + 10 + Instance.program.length"),
                        ("(snapshot : age ≤ 346) (n".encode(),"(snapshot : age ≤ 347) (n".encode()),
                        ("1010 ≤ d ∧ d ≤ 1073".encode(),"1010 ≤ d ∧ d ≤ 1072".encode()),
                        ("age+t ≤ 1419".encode(),"age+t ≤ 1418".encode())]:
            with self.subTest(claim=old):
                report=subprocess.run(["lean","--stdin"],capture_output=True,timeout=60,input=edit(original,old,new))
                self.assertNotEqual(report.returncode,0)
                self.assertIn(b"error:",report.stdout+report.stderr)


if __name__=="__main__":
    unittest.main(verbosity=2)
