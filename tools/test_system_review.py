"""Check that the independent replay rejects altered schedules and guests."""
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

import review
import review_system as system


class TestDeployment(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        review.prepare()
        root = review.ROOT
        cls.guest = (root/"dist/systems/strict/task-0.wasm").read_bytes()
        cls.other = (root/"dist/systems/control/task-0.wasm").read_bytes()
        cls.code = (root/"systems/strict.cw").read_bytes()
        cls.host = (root/"profiles/local.host").read_bytes()
        cls.config = (root/"systems/strict.cws").read_bytes().replace(b"../profiles/",b"")

    def setUp(self):
        folder = TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        self.root = Path(folder.name)
        self.manifest = self.root/"conf.cws"
        self.manifest.write_bytes(self.config)
        (self.root/"strict.cw").write_bytes(self.code)
        (self.root/"local.host").write_bytes(self.host)
        (self.root/"task-0.wasm").write_bytes(self.guest)
        # Review must ignore every supplied proof or report, even one that
        # would fail or print an apparent success when run.
        (self.root/"System.lean").write_text("#check missing\n")
        (self.root/"schedule.txt").write_text("Every task succeeds.\n")

    def check(self,examples=None):
        return system.check(self.manifest,self.root,examples)

    def test_all_deployments_import_the_job_proofs(self):
        def imports(source):
            return {line for line in source.splitlines() if line.startswith("import ")}
        job = imports(review.SCRIPT.read_text(encoding="utf-8"))
        for mode in ({}, {"events":True}, {"mixed":True}, {"mixed":True,"refute":True}):
            self.assertLessEqual(job,imports(system.template(1,**mode)),mode)

    def test_guest_without_author_proof(self):
        report=self.check({0:"0,65"})
        self.assertEqual(report["theorem"],"ReviewSystem.deadlines")
        self.assertEqual(report["tasks"][0]["opcodes"],{"begin":82,"finish":52,"joint":134})

    def test_one_more_nanosecond(self):
        self.manifest.write_bytes(self.config.replace(b"4720", b"4721"))
        with self.assertRaisesRegex(review.Rejected,"error:"):
            self.check()

    def test_other_valid_module(self):
        (self.root/"task-0.wasm").write_bytes(self.other)
        with self.assertRaisesRegex(review.Rejected,"error:"):
            self.check()

    def test_one_byte_too_little(self):
        self.manifest.write_bytes(self.config.replace(b"65536", b"65535"))
        with self.assertRaisesRegex(review.Rejected,"error:"):
            self.check()

    def test_individually_admissible_but_colliding(self):
        self.manifest.write_bytes(self.config.replace(b"65536",b"131072")+b"\nrun strict.cw local.host\n")
        (self.root/"task-1.wasm").write_bytes(self.guest)
        with self.assertRaisesRegex(review.Rejected,"error:"):
            self.check()

    def test_reject_out_of_scope_input(self):
        for examples in ({1:"0,0"}, {0:"0,65#eval 1"}, {0:"-1,2"}):
            with self.assertRaisesRegex(review.Rejected,"unknown example|bad initial witness"):
                self.check(examples)
        for label in (b"/task.cw", b"..//task.cw", b"a\\b.cw", b"paths.py"):
            with self.assertRaisesRegex(review.Rejected,"relative source"):
                system.paths(self.config.replace(b"strict.cw",label))

    def test_no_incomplete_or_extra_theorem(self):
        for message in ["", "'ReviewSystem.layout' depends on axioms: [sorryAx]",
                        "'ReviewSystem.job9' does not depend on any axioms",
                        "'ReviewSystem.deadlines' does not depend on any axioms\n"*2]:
            with self.assertRaises(review.Rejected):
                system.proof_log(message,[{}])


if __name__=="__main__":
    unittest.main(verbosity=2)
