"""Cross-check contract proofs directly from bytes. Also test fail-closed CLI use."""
from hashlib import sha256
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

import review
import review_contract as verifier

ROOT = review.ROOT
CLI = ROOT / "target/release" / ("clockwing.exe" if os.name == "nt" else "clockwing")
WEAK = ROOT / "examples/thermal.cw"
FULL = ROOT / "paper/examples/complete.cw"
ORDER = """task Order period 1000 deadline 100 fresh 110
input high : bool at 20
input low : int[-2,2] at 0
output first : int[-2,2] at 20 fallback 0
output second : bool at 1 fallback false
requires high
write second = high
write first = low
ensures result(second) == high
"""


class ContractReview(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        verifier.prepare()
        cls.folder = TemporaryDirectory()
        cls.addClassCleanup(cls.folder.cleanup)
        cls.task = Path(cls.folder.name) / "case.cw"

    def test_maximum_needs_both_clauses(self):
        full = ROOT / "programs/maximum.cw"
        strong = verifier.check(full)
        self.assertEqual(strong["theorem"], "ReviewContract.determined")
        no_membership = b"".join(line for line in full.read_bytes().splitlines(keepends=True)
                                 if b"any x" not in line)
        self.assertNotEqual(no_membership, full.read_bytes())
        self.task.write_bytes(no_membership)
        weak = verifier.check(self.task, case="8,-3,5,2", alternative="9")
        self.assertEqual(weak["theorem"], "ReviewContract.alternatives")
        with self.assertRaises(review.Rejected):
            verifier.check(full, case="8,-3,5,2", alternative="9")

    def test_reply_determines_value_and_state_but_not_ignored_storage(self):
        src = ROOT / "programs/credit.cw"
        strong = verifier.check(src, state=True)
        self.assertEqual(strong["theorem"], "ReviewContract.determined")
        # Take(1) from credit 1 returns Balance(0) and leaves 0. Only
        # the unused Need field changes in the first candidate.
        witness = dict(case="0,1,1,1", alternative="0,0,2,0")
        with self.assertRaises(review.Rejected):
            verifier.check(src, **witness)
        raw = verifier.check(src, packed=True, **witness)
        self.assertEqual(raw["theorem"], "ReviewContract.alternatives")
        with self.assertRaises(review.Rejected):
            verifier.check(src, packed=True, case="0,1,1,1", alternative="0,1,1,0")

    def test_optional_return_uses_the_declared_observation(self):
        src = ROOT / "programs/search.cw"
        strong = verifier.check(src)
        self.assertEqual(strong["theorem"], "ReviewContract.determined")
        # A missing key fixes the tag to zero. The stored payload is free.
        example = dict(case="0,0,0,0,5", alternative="0,3")
        with self.assertRaises(review.Rejected):
            verifier.check(src, **example)
        raw = verifier.check(src, packed=True, **example)
        self.assertEqual(raw["theorem"], "ReviewContract.alternatives")
        self.assertEqual(raw["scope"], "packed outputs")
        # A present payload may not change, even in the packed view.
        with self.assertRaises(review.Rejected):
            verifier.check(src, packed=True, case="5,0,0,5,5", alternative="1,3")

    def test_projection_follows_nested_tags_and_old_cells(self):
        self.task.write_text("""fn remember(x: bool?) -> bool?
            ensures { result == last }
            ensures { after(last) == x }
            {state last: bool? = none(bool); let old = last; last = x; return old;}
            entry remember deadline 1ms fallback none(bool);""", encoding="utf-8")
        self.assertEqual(verifier.check(self.task, state=True)["theorem"],
                         "ReviewContract.determined")
        # Only the payload of the absent next value changes.
        witness = dict(case="0,0,0,0", alternative="0,0,0,1", state=True)
        with self.assertRaises(review.Rejected):
            verifier.check(self.task, **witness)
        self.assertEqual(verifier.check(self.task, packed=True, **witness)["scope"],
                         "packed outputs and next state")
        self.task.write_text("""fn keep(x:bool??) -> bool?? ensures { result == x } {return x;}
            entry keep deadline 3ms fallback none(bool?);""", encoding="utf-8")
        self.assertEqual(verifier.check(self.task)["theorem"],"ReviewContract.determined")
        with self.assertRaises(review.Rejected):
            verifier.check(self.task, case="0,0,0", alternative="0,1,1")

    def test_strong_claim(self):
        result = verifier.check(FULL, state=True)
        self.assertEqual(result["theorem"], "ReviewContract.determined")
        self.assertEqual(result["sha256"], sha256(FULL.read_bytes()).hexdigest())

    def test_weaker_specification(self):
        alternative = dict(case="60,0", alternative="1,0")
        result = verifier.check(WEAK, **alternative)
        self.assertEqual(result["theorem"], "ReviewContract.alternatives")
        with self.assertRaises(review.Rejected):
            verifier.check(WEAK)
        with self.assertRaises(review.Rejected):
            verifier.check(FULL, **alternative)

    def test_state_only_alternative(self):
        with self.assertRaises(review.Rejected):
            verifier.check(WEAK, case="60,0", alternative="0,1")
        result = verifier.check(WEAK, state=True, case="60,0", alternative="0,1")
        self.assertEqual(result["scope"], "outputs and next state")

    def test_private_cells_and_clock(self):
        result = verifier.check(ROOT / "blocks/merge.cw", state=True,
                                case="0,1,1,1,0,0", alternative="0,0,0,1,0")
        self.assertEqual(result["theorem"], "ReviewContract.alternatives")
        result = verifier.check(ROOT / "timed/settle.cw", state=True,
                                case="8,1,0,0,0,0", alternative="1,1,0,0,0,1,1")
        self.assertEqual(result["theorem"], "ReviewContract.alternatives")

    def test_declaration_order_precondition_and_negatives(self):
        self.task.write_bytes(ORDER.encode())
        with self.assertRaises(review.Rejected):
            verifier.check(self.task, case="1,-1", alternative="-2,1")
        result = verifier.check(self.task, initial="1,0", case="1,-1", alternative="-2,1")
        self.assertEqual(result["theorem"], "ReviewContract.alternatives")

    def test_no_vacuity(self):
        for text in (ORDER.replace("requires high", "requires false"),
                     ORDER.replace("write second = high", "write second = false")):
            self.task.write_bytes(text.encode())
            with self.assertRaises(review.Rejected):
                verifier.check(self.task, initial="1,0", case="1,-1", alternative="-2,1")

    def test_witness_requires_exact_values(self):
        for request in [dict(case="60,0", alternative="1"), dict(case="60", alternative="1,0"),
                        dict(case="126,0", alternative="1,0"), dict(case="60,0", alternative="2,0"),
                        dict(case="60,0", alternative="0,0")]:
            with self.subTest(request=request), self.assertRaises(review.Rejected):
                verifier.check(WEAK, **request)
        for args in (dict(initial="#eval foo"), dict(case="60,0"), dict(alternative="1,0")):
            with patch.object(subprocess, "run", side_effect=AssertionError), self.assertRaises(review.Rejected):
                verifier.check(WEAK, **args)

    def test_missing_claim_or_unexpected_axiom(self):
        log = "Read 331 source bytes.\n"
        for key in ["code", "listed", "layout", "safe", "feasible", "valid", "interpretation", "unique", "determined", "values"]:
            log += f"'ReviewContract.{key}' depends on axioms: [propext, Quot.sound]\n"
        verifier.evidence(log, 331, False)
        for bad in [log.replace("propext", "sorryAx", 1), log.replace("331", "2"),
                    log.replace("unique", "determined"), log + "warning\n", log + log]:
            with self.assertRaises(review.Rejected):
                verifier.evidence(bad, 331, False)
        with self.assertRaises(review.Rejected):
            verifier.evidence(log, 331, True)

    def test_strict_cli_and_reordered_proof(self):
        def run(*args, expected=0):
            p = subprocess.run([CLI, "contract", *args], cwd=ROOT, timeout=360, capture_output=True)
            data = p.stdout + p.stderr
            self.assertEqual(p.returncode, expected, data)
            return data
        self.assertIn(b"Determinacy.alternatives", run(WEAK, "--require-unique", expected=1))
        self.assertIn(b"Determinacy.determined", run(FULL, "--state", "--require-unique"))
        proof = Path(self.folder.name) / "Proof.lean"
        proof.write_bytes(run(WEAK, "--lean"))
        self.assertIn(b"Determinacy.alternatives", run(WEAK, "--check", proof))
        self.assertIn(b"differs", run(WEAK, "--state", "--check", proof, expected=1))
        proof.write_bytes(proof.read_bytes() + b"-- changed\n")
        self.assertIn(b"differs", run(WEAK, "--check", proof, expected=1))


if __name__ == "__main__":
    unittest.main(verbosity=2)
