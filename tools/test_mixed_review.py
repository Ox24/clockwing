"""Audit mixed admission and negative claims using the fixed reviewer."""
from pathlib import Path
from tempfile import TemporaryDirectory
import json
import sys
import unittest

import review
import review_system as system

ROOT = review.ROOT
KIT = "--kit" in sys.argv
GENERATED = ROOT / ("events/generated" if KIT else "dist/events")


class MixedReview(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        review.prepare()

    def setUp(self):
        temp = TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name)
        self.guest = self.root / "guests"
        self.guest.mkdir()
        (self.root / "events").mkdir()
        (self.root / "programs").mkdir()
        self.trace = self.root / "events/tie.txt"
        self.trace.write_bytes((ROOT / "events/tie.txt").read_bytes())
        self.data = {name: json.loads((ROOT / f"research/results/{name}-review.json").read_bytes())
                     for name in ("mixed", "miss")}

    def prepare(self, miss):
        name = "overload" if miss else "mixed"
        self.manifest = self.root / f"events/{name}.cws"
        raw = (ROOT / f"events/{name}.cws").read_bytes()
        self.manifest.write_bytes(raw)
        for i, labels in enumerate(system.paths(raw, mixed=True)):
            for label in labels:
                (self.root/"events"/label).write_bytes((ROOT/"events"/label).read_bytes())
            task = f"task-{i}.wasm"
            (self.guest/task).write_bytes((GENERATED/name/task).read_bytes())
        # These reports and scripts cannot influence review.
        for item in ["System.lean", "Miss.lean", "schedule.txt", "miss.txt"]:
            (self.guest/item).write_text("fabricated\n", encoding="utf-8")

    def verify(self, miss):
        return system.check(self.manifest, self.guest, mixed=True,
                            witness=self.trace if miss else None)

    def test_receipts_ignore_external_proof_scripts(self):
        for miss in [True, False]:
            self.prepare(miss)
            self.assertEqual(self.verify(miss), self.data["miss" if miss else "mixed"])

    def test_tie_order_and_strict_boundary(self):
        self.prepare(True)
        self.trace.write_bytes(b"0 0\n0 1\n")
        with self.assertRaisesRegex(review.Rejected, "error:"):
            self.verify(True)
        self.trace.write_bytes(b"0 1\n0 0\n")
        self.manifest.write_bytes(self.manifest.read_bytes().replace(b"100001", b"100000"))
        with self.assertRaisesRegex(review.Rejected, "error:"):
            self.verify(True)

    def test_trace_cannot_stop_before_a_required_tie(self):
        self.prepare(True)
        self.trace.write_bytes(b"0 1\n0 0\n1000000 1\n")
        with self.assertRaisesRegex(review.Rejected, "error:"):
            self.verify(True)

    def test_changed_phase_cannot_keep_the_admission_proof(self):
        self.prepare(False)
        phase = self.root / "events/offset.host"
        phase.write_bytes(phase.read_bytes().replace(b"phase 200", b"phase 0"))
        with self.assertRaisesRegex(review.Rejected, "error:"):
            self.verify(False)

    def test_wrong_guest_cannot_establish_a_negative_claim(self):
        self.prepare(True)
        (self.guest/"task-0.wasm").write_bytes((self.guest/"task-1.wasm").read_bytes())
        with self.assertRaises(review.Rejected):
            self.verify(True)

    def test_modes_and_proof_names_are_not_interchangeable(self):
        self.prepare(True)
        with self.assertRaisesRegex(review.Rejected, "mixed"):
            system.check(self.manifest, self.guest, witness=self.trace)
        with self.assertRaisesRegex(review.Rejected, "one deployment mode"):
            system.template(2, events=True, mixed=True)
        with self.assertRaisesRegex(review.Rejected, "unexpected"):
            system.proof_log("'ReviewEvents.deadlines' does not depend on any axioms", [], mixed=True)
        for refute, name in [(True, "deadlines"), (False, "refuted"), (True, "job7")]:
            with self.assertRaisesRegex(review.Rejected, "unexpected"):
                system.proof_log(f"'ReviewMixed.{name}' does not depend on any axioms", [],
                                 mixed=True, refute=refute)
        self.trace.write_bytes(b"0 0\n"*129)
        with self.assertRaisesRegex(review.Rejected, "128 releases"):
            self.verify(True)


if __name__ == "__main__":
    if KIT:
        sys.argv.remove("--kit")
    unittest.main()
