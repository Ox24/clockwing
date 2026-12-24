"""Check the sporadic admission boundary using no compiler or generated proof."""
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

import review
import review_system as system


class EventReview(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        review.prepare()
        root = review.ROOT
        cls.guest = root/"dist/events/streams"
        cls.config = (root/"events/streams.cws").read_bytes().replace(b"../programs/", b"")
        cls.source = root/"programs"
        cls.host = (root/"events/events.host").read_bytes()

    def setUp(self):
        temp = TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name)
        for name in ("stream.cw","packets.cw"):
            (self.root/name).write_bytes((self.source/name).read_bytes())
        (self.root/"events.host").write_bytes(self.host)
        self.manifest = self.root/"events.cws"
        self.manifest.write_bytes(self.config.replace(b"fifo 3000",b"fifo 5934"))
        (self.root/"System.lean").write_text("#check missing\n")
        (self.root/"schedule.txt").write_text("Every task succeeds.\n")
        for i in range(2):
            file = f"task-{i}.wasm"
            (self.root/file).write_bytes((self.guest/file).read_bytes())

    def check(self):
        return system.check(self.manifest,self.root,{0:"0,0,1,0,0,0,0,0"},events=True)

    def test_equal_jitter_with_no_supplied_proof(self):
        report=self.check()
        self.assertEqual(report["theorem"],"ReviewEvents.deadlines")

    def test_one_more_ns_in_front_price(self):
        self.manifest.write_bytes(self.manifest.read_bytes().replace(b"entry 6000",b"entry 6001"))
        with self.assertRaisesRegex(review.Rejected,"error:"):
            self.check()

    def test_wrong_protocol(self):
        with self.assertRaisesRegex(review.Rejected,"expected run"):
            system.check(self.manifest,self.root)
        with self.assertRaisesRegex(review.Rejected,"FIFO manifest"):
            system.paths(self.config.split(b"\n",1)[1],True)

    def test_guest_order(self):
        (self.root/"task-0.wasm").write_bytes((self.root/"task-1.wasm").read_bytes())
        with self.assertRaisesRegex(review.Rejected,"error:"):
            self.check()

    def test_cannot_use_periodic_evidence(self):
        with self.assertRaisesRegex(review.Rejected,"periodic proof"):
            system.proof_log("'ReviewSystem.deadlines' does not depend on any axioms",[],True)


if __name__=="__main__":
    unittest.main(verbosity=2)
