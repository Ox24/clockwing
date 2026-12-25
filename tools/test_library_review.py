"""Independent, fixed Lean checks of libraries, projects and negative controls."""
from hashlib import sha256
from pathlib import Path
import os
import subprocess
import tempfile
import unittest
from unittest.mock import patch

import review
import review_library as reader


class DirectReview(unittest.TestCase):
    def test_timeout_targets_lean(self):
        # A wrapper that exits without its child can leave output pipes open.
        # Check which process received the timeout, independently of load.
        with self.assertRaises(subprocess.TimeoutExpired) as caught:
            review.run_lean(os.environ, source=b"import Std\n#eval IO.sleep 3000\n", timeout=0.25)
        command = caught.exception.cmd
        self.assertIn(Path(command[0]).name, ("lean", "lean.exe"))
        self.assertIn("--stdin", command)
        good = review.run_lean(os.environ, source=b"example : 2 < 7 := by decide\n", timeout=60)
        self.assertEqual(good.returncode, 0)
        bad = review.run_lean(os.environ, source=b"example : False := by decide\n", timeout=60)
        self.assertNotEqual(bad.returncode, 0)

    def test_script_source_is_unambiguous(self):
        with self.assertRaises(ValueError):
            review.run_lean(os.environ, timeout=1)
        with self.assertRaises(ValueError):
            review.run_lean(os.environ, source=b"", file=review.SCRIPT, timeout=1)


class SourceReview(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        reader.prepare()

    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        self.example = Path(self.temp.name) / "module.cw"

    def test_definitions_and_specializations(self):
        src = review.ROOT / "programs/center.cw"
        result = reader.check(src, ["mean[1]=-9", "center[2]=-1,1"])
        self.assertEqual(result["sha256"], sha256(src.read_bytes()).hexdigest())
        self.assertEqual(result["theorem"], "ReviewLibrary.verified")
        self.assertEqual([x["name"] for x in result["definitions"]],
                         [f"{f}[{i}]" for f in ("mean","center") for i in range(1,5)])
        self.assertEqual([x["operations"] for x in result["definitions"]], [9,12,15,18,17,35,46,57])

    def test_a_false_contract_in_an_unused_size_is_rejected(self):
        source = b"""fn first[N in 1..=3](xs: [u8;N]) -> u8
    ensures { N != 2 || result == xs[1 % N] }
{
    return xs[0];
}
entry first[3] deadline 120us fallback 0;
"""
        self.example.write_bytes(source)
        with self.assertRaises(review.Rejected):
            reader.check(self.example)
        self.example.write_bytes(source.replace(b"xs[1 % N]", b"xs[0]"))
        self.assertEqual(len(reader.check(self.example)["definitions"]), 3)

    def test_admission_is_required_and_samples_are_data(self):
        source = b"""fn offset(x: i8) -> i8
    requires { x >= 1 }
    ensures { result == x }
{
    return x;
}
fn constant() -> u8 { return 7; }
"""
        self.example.write_bytes(source)
        for args in ([], ["offset=0"], ["offset=128"], ["offset=1,2"], ["other=1"]):
            with self.subTest(args=args), self.assertRaises(review.Rejected):
                reader.check(self.example, args)
        answer = reader.check(self.example, ["constant=", "offset=1"])
        self.assertEqual(answer["initial"], {"constant":"", "offset":"1"})
        self.example.write_bytes(source.replace(b"x >= 1", b"x >= 1 && x < 1"))
        with self.assertRaises(review.Rejected):
            reader.check(self.example, ["offset=1"])

    def test_project_proof_uses_original_manifest_and_files(self):
        root = Path(self.temp.name)
        main = root / "main.cwp"
        main.write_bytes(b"# One helper and one user\nsource sum.cw\nsource main.cw\n")
        helper = root / "sum.cw"
        helper.write_bytes(b"fn twice(x:i8)->i16 {return x+x;}")
        (root/"main.cw").write_bytes(b"fn apply(y:i8)->i16 ensures{result == y*2}{return twice(y);}")
        result = reader.check(main)
        self.assertEqual(result["theorem"], "ReviewLibrary.project")
        self.assertEqual(list(result["files"]), ["manifest", "sum.cw", "main.cw"])
        self.assertEqual(result["files"]["manifest"], sha256(main.read_bytes()).hexdigest())
        self.assertEqual(result["files"]["sum.cw"], sha256(helper.read_bytes()).hexdigest())
        linked = helper.read_bytes()+b"\n"+(root/"main.cw").read_bytes()+b"\n"
        self.assertEqual(result["sha256"], sha256(linked).hexdigest())
        self.assertEqual([d["name"] for d in result["definitions"]], ["twice","apply"])

        freeze = review.freeze_project
        def wrong(work, extra, env):
            freeze(work, extra, env)
            with open(env["CW_UNIT_0"],"ab") as output:
                output.write(b"\n")
        with patch.object(review,"freeze_project",wrong), self.assertRaises(review.Rejected):
            reader.check(main)
        helper.write_bytes(helper.read_bytes().replace(b"x+x", b"x-x"))
        with self.assertRaises(review.Rejected):
            reader.check(main)

    def test_nested_data_and_hidden_fields(self):
        result = reader.check(review.ROOT / "programs/credit.cw")
        self.assertEqual([(x["name"],x["cells"]) for x in result["definitions"]],
                         [("change",0),("accounts",0),("transfer",1)])

    def test_entry_only_and_broken_samples_cannot_succeed(self):
        for body in (b"entry f deadline 100us fallback 0;", b"// unused\n",
                     (review.ROOT/"examples/thermal.cw").read_bytes()):
            self.example.write_bytes(body)
            with self.assertRaises(review.Rejected):
                reader.check(self.example)
        for samples in (["x"], ["x=1", "x=2"], ["mean[1]=0,1.0"], ["x=0\n#print axioms hi"],
                        ["y[]=3"], ["nope=0;exit"],["name[03]=4"]):
            with self.subTest(samples=samples), self.assertRaises(review.Rejected):
                reader.initial_values(samples)

    def test_incomplete_or_unexpected_output_is_rejected(self):
        word = 128+ord("a")
        log = f"Unit {word} 3 2.\nRead 43 source bytes and 1 units.\n"
        for key in ["parsed","nonempty","prepared","listed","safe","verified","retained","invariants","sharing","slots"]:
            log += f"'ReviewLibrary.{key}' depends on axioms: [propext, Quot.sound]\n"
        self.assertEqual(reader.evidence(log,43,False),[dict(name="a",operations=3,cells=2)])
        for size in (0, 1, 16):
            history = log.replace("3 2.", f"3 2 history {size}.")
            self.assertEqual(reader.evidence(history,43,False)[0]["history"], size)
        both = log.replace("3 2.", "12 2 history 1 invariants 2.")
        self.assertEqual(reader.evidence(both,43,False),[dict(name="a",operations=12,cells=2,history=1,invariants=2)])
        slots = ",".join(map(str,range(12))) + ",3"*1012
        shared = both.replace("invariants 2.", f"invariants 2 reused 1012 slots {slots}.")
        self.assertEqual(reader.evidence(shared,43,False)[0]["reused"],1012)
        for bad in (shared.replace("1012 slots", "1013 slots"), shared.replace("1012 slots", "0 slots"),
                    shared.replace("1012 slots","1011 slots"), shared.replace("0,1,2","0,2,1"),
                    shared.replace("0,1,2","00,1,2"),shared.replace(",10,11,",",10,10,"),
                    shared.replace("1,2,3","1,2,256"),shared.split("'ReviewLibrary.slots'")[0],
                    shared.split("'ReviewLibrary.sharing'")[0],
                    both.replace("invariants 2.", "invariants 0."), both.replace("12 2", "12 0"),
                    both.replace("12 2", "8 2"), both.split("'ReviewLibrary.invariants'")[0],
                    log.replace("3 2.", "3 2 history 17."), log.replace("3 2.", "3 2 history -1."),
                    log.replace("3 2.", "3 2 history 00."), log+log, log.split("'ReviewLibrary.retained'")[0], log.replace("propext","sorryAx"), log.replace("prepared","verified"),
                    log.replace("1 units","2 units"),log.replace("3 2.","3 17."),
                    log.replace("43 source","41 source"),log+"warning\n",log.split("Read")[0]):
            with self.assertRaises(review.Rejected):
                reader.evidence(bad,43,False)
        with self.assertRaises(review.Rejected):
            reader.evidence(log,43,True)


if __name__ == "__main__":
    unittest.main(verbosity=2)
