"""Cross-check state predicates from source and counterexample to the decoded guest."""
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

import programs
import review
import review_case
import review_library

ROOT = review.ROOT
KIT = "--kit" in sys.argv
CLI = ROOT / ("" if KIT else "target/release") / ("clockwing.exe" if os.name == "nt" else "clockwing")
HOST = ROOT / "profiles/local.host"
HERE = ROOT / "projects/rolling"
ROLLING = HERE / "rolling.cw"
RAILS = HERE / "rails.cw"
PAGE = HERE / "page.cw"


def variants():
    code = PAGE.read_text(encoding="utf-8")
    wrong = code.replace("else { 0 }", "else { 2 }")
    weak = wrong.replace("{ 1 } else", "{ 0 } else")
    return dict(working=code, wrong=wrong, weak=weak,
                tight=weak.replace("active != 2", "active == 0"),
                start=code.replace("Page = 0", "Page = 2"))


class Invariants(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        review_library.prepare()
        review_case.prepare()
        review.prepare()

    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.work = Path(tmp.name)

    def cli(self, *args, fail=False):
        result = subprocess.run([CLI, *args], cwd=self.work, env=review.cli_env(),
                                capture_output=True, timeout=1800)
        out = (result.stdout + result.stderr).decode("utf-8").replace("\r\n", "\n")
        self.assertEqual(result.returncode, int(fail), (args, out[:600], out[-300:]))
        return out

    def write(self, text):
        path = self.work / "sample.cw"
        path.write_bytes(text.encode("utf-8"))
        return path

    def test_four_byte_behavior(self):
        self.assertIn("14 checks", self.cli("test", ROLLING, HERE/"rolling.cwt"))
        self.assertEqual(self.cli("verify", ROLLING).count("LibraryProof.invariants"), 3)
        units = review_library.check(ROLLING)["definitions"]
        self.assertEqual([(i["name"],i["invariants"]) for i in units],
                         [(f"rolling[{n}]",1) for n in range(2,5)])
        programs.check_proof(self.cli("verify", ROLLING, "--lean").encode(),
                             (HERE/"Behavior.lean.inc").read_bytes(), "Rolling",
                             ("exact_source","history","four_calls","every_history"))
        rows = self.cli("simulate", ROLLING, HOST, HERE/"rolling.cwr").strip().splitlines()
        self.assertEqual([(row.split(" · ")[1].split(" ")[0],int(row.split(" · ")[2])) for row in rows],
                         [("Ok",17),("Ok",272),("Ok",282),("Late",0),("Ok",23),
                          ("Sequence",0),("Ok",0),("Ok",16)])

    def test_decoded_guest(self):
        folder = self.work/"checked"
        self.assertIn("Origin.invariants", self.cli("verify",ROLLING,HOST,"--emit",folder))
        guest = folder/"program.wasm"
        receipt = review.review(ROLLING, HOST, guest)
        self.assertEqual(receipt["state_theorem"], "Review.invariants")
        self.assertEqual(receipt["opcodes"], dict(begin=366, finish=67, joint=433))
        self.assertEqual(receipt["sizes"]["binary"], 2776)
        self.cli("attest",ROLLING,HOST,guest,"--check",folder/"Origin.lean")
        # A price used only for admission can change without changing the guest.
        other = self.work/"other.host"
        other.write_bytes(HOST.read_bytes().replace(b"step 2", b"step 1"))
        self.assertIn("78 us / 126 us", self.cli("check", ROLLING, other))
        cheaper = review.review(ROLLING, other, guest)
        self.assertEqual(cheaper["sha256"]["binary"], receipt["sha256"]["binary"])
        self.assertNotEqual(cheaper["sha256"]["profile"], receipt["sha256"]["profile"])
        # A different publication reserve changes the guest's own late test.
        other.write_bytes(HOST.read_bytes().replace(b"commit 10", b"commit 9"))
        self.assertIn("ADMITTED", self.cli("check", ROLLING, other))
        with self.assertRaises(review.Rejected):
            review.review(ROLLING, other, guest)
        # Mere byte agreement is insufficient if the price violates the deadline.
        other.write_bytes(HOST.read_bytes().replace(b"step 2", b"step 3"))
        self.assertIn("174 us / 126 us", self.cli("check", ROLLING, other,fail=True))
        with self.assertRaises(review.Rejected):
            review.review(ROLLING, other, guest)
        before = bytearray(guest.read_bytes())
        before[len(before)//2] ^= 1
        guest.write_bytes(before)
        self.cli("attest",ROLLING,HOST,guest,"--check",folder/"Origin.lean",fail=True)
        with self.assertRaises(review.Rejected):
            review.review(ROLLING, HOST, guest)

    def test_deadline_and_failure_modes(self):
        code = ROLLING.read_text(encoding="utf-8")
        for size in (2,3,4):
            text = code.replace("rolling[4]",f"rolling[{size}]")
            operations = 20 + 7 * size
            time = 30 + 2 * operations
            report = self.cli("check",self.write(text),HOST)
            self.assertIn(f"{operations} instructions · 1280 B",report)
            self.assertIn(f"{time} us / 126 us",report)
            shorter = self.write(text.replace("126us",f"{time-1}us"))
            self.assertIn(f"{time} us / {time-1} us",self.cli("check",shorter,HOST,fail=True))
            no_invariant = self.write(text.replace("    invariant { total == sum i in 0..N { samples[i] } }\n",""))
            self.assertIn(f"{18+5*size} instructions",self.cli("check",no_invariant,HOST))
        for changed in (code.replace("    invariant { total == sum i in 0..N { samples[i] } }\n",""),
                        code.replace("total - samples[N - 1]", "total - samples[0]")):
            path = self.write(changed)
            self.assertIn("counterexample",self.cli("verify",path,fail=True))
            with self.assertRaises(review.Rejected):
                review_library.check(path)
        narrowed = self.write(code.replace("    ensures { result", "    history 3\n    ensures { result"))
        self.assertIn("history", self.cli("check",narrowed,fail=True))
        with self.assertRaises(review.Rejected):
            review_library.check(narrowed)
        start = self.write(code.replace("* N)] = 0", "* N)] = 1"))
        for args in ((), (HOST,)):
            self.assertIn("initial state violates", self.cli("check",start,*args,fail=True))
        with self.assertRaises(review.Rejected):
            review_library.check(start)

    def test_nested_instances(self):
        path = self.write("""fn toggle(x: bool) -> bool history 1 {
    state yes: bool = false;
    state no: bool = true;
    invariant { yes != no }

    let was = yes;
    yes = x;
    no = !x;
    return was;
}

fn pair(a: bool, b: bool) -> [bool; 2] history 1 {
    state ready: bool = true;
    invariant { ready }

    let left = step toggle(a);
    let right = step toggle(b);
    return [left, right];
}

entry pair deadline 500us fallback [false, false];
""")
        self.assertIn("state invariants 3",self.cli("verify",path))
        programs.check_proof(self.cli("verify",path,"--lean").encode(),
                             (HERE/"Nested.lean.inc").read_bytes(), "NestedChecks",
                             ("owns_both","unmarked","sibling","parent","value","same_shape"))
        units = review_library.check(path)["definitions"]
        self.assertEqual([(u["history"],u["invariants"]) for u in units],[(1,1),(1,3)])
        self.assertIn("Origin.invariants",self.cli("verify",path,HOST))
        frames = self.cli("trace",path,"--frames","pair(true,false)","pair(false,true)")
        self.assertEqual(frames.count("\tinvariant\ttrue"),6)
        self.assertEqual(frames.count("\tpreserve\ttrue"),6)

    def test_paired_predicates(self):
        programs.check_proof(self.cli("verify", RAILS, "--lean").encode(),
                             (HERE/"Reject.lean.inc").read_bytes(), "RejectState",
                             ("correct","not_postcondition","not_value","not_backwards","not_missing",
                              "not_duplicate","not_an_input","not_equal"))
        self.assertEqual(review_library.check(RAILS)["definitions"][0]["invariants"],1)
        code = RAILS.read_text(encoding="utf-8")
        for term in ("bit","after(positive)","valid","result","1","id(negative)"):
            path = self.write("fn id(x:bool)->bool {return x;}\n" +
                              code.replace("invariant { positive != negative }","invariant { "+term+" }"))
            self.cli("check",path,fail=True)
            with self.assertRaises(review.Rejected):
                review_library.check(path)
        self.refuted(code.replace("negative = !bit;", "negative = bit;"),"rails",9,1)

    def refuted(self, code, name, slot, calls):
        path = self.write(code)
        saved = self.work/"fail.cwt"
        out = self.cli("verify",path,"--save-case",saved,fail=True)
        self.assertIn("state invariant before commit",out)
        self.assertEqual(saved.read_text(encoding="utf-8").count("accept "),calls)
        self.cli("refute",path,saved)
        finding = review_case.check(path,saved,(name,str(slot)))
        self.assertEqual(finding["slot"],slot)
        with self.assertRaises(review.Rejected):
            review_library.check(path)

    def test_induction_vs_reachability(self):
        cases = variants()
        self.assertEqual(len(set(cases.values())),5)
        for key, admitted in (("working",4),("tight",2)):
            path = self.write(cases[key])
            self.assertIn(f"6 cases · {admitted} admitted",self.cli("explore",path))
            self.assertIn("LibraryProof.invariants",self.cli("verify",path))
            self.assertEqual(review_library.check(path)["definitions"][0]["invariants"],1)
        for key in ("start","weak"):
            path = self.write(cases[key])
            saved = self.work/"unavailable.cwt"
            reason = "initial state violates" if key=="start" else "no successful call history"
            self.assertIn(reason,self.cli("explore",path,"--save-case",saved,fail=True))
            self.assertFalse(saved.exists())
            self.cli("verify",path,fail=True)
            with self.assertRaises(review.Rejected):
                review_library.check(path)
        self.refuted(cases["wrong"],"select_page",17,2)


if __name__ == "__main__":
    unittest.main(argv=[s for s in sys.argv if s!="--kit"],verbosity=2)
