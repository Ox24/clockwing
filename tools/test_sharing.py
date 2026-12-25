"""Cross-check every released example and reject invalid slot assignments."""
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
FULL = "--full" in sys.argv
CLI = ROOT / ("" if KIT else "target/release") / ("clockwing.exe" if os.name == "nt" else "clockwing")
HOST = ROOT / "profiles/local.host"
HERE = ROOT / "projects/pulse"
PULSE = HERE / "pulse.cw"
WINDOWS = HERE / "windows.cw"
FAULT = """shared fn invert(x: bool) -> bool {
    return !x;
}

fn agree(x: bool) -> bool {
    let a = invert(x);
    let b = invert(x);
    assert a != b;
    return a;
}

entry agree deadline 100us fallback false;
"""


class Sharing(unittest.TestCase):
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
                                capture_output=True, timeout=2400)
        out = (result.stdout + result.stderr).decode("utf-8").replace("\r\n", "\n")
        self.assertEqual(result.returncode, int(fail), (args, out[:600], out[-300:]))
        return out

    def write(self, text, name="sample.cw"):
        path = self.work / name
        path.write_bytes(text.encode("utf-8"))
        return path

    def compare_slots(self, path, unit):
        table = self.cli("ir",path,"--slots").strip().splitlines()
        self.assertEqual(table[0].split("\t"),["request","slot","first","source","call","function","instruction"])
        rows = [line.split("\t") for line in table[1:]]
        self.assertEqual([int(row[0]) for row in rows],list(range(len(rows))))
        self.assertEqual([int(row[1]) for row in rows],unit["slots"])
        for request,number,first,line,site,name,op in rows:
            self.assertEqual(int(first),unit["slots"].index(int(number)))
            if request != first:
                self.assertIn(op.split("(")[0], ("Binary","Not","Select","Const"))
            self.assertTrue(name and int(line)>0 and int(site)>0)

    def test_application(self):
        self.assertIn("7 checks",self.cli("test",PULSE,HERE/"pulse.cwt"))
        self.assertIn("4 checks",self.cli("test",WINDOWS,HERE/"windows.cwt"))
        for path in (PULSE, WINDOWS):
            self.cli("fmt",path,"--check")
        receipt = review_library.check(PULSE)
        self.assertEqual(receipt["sharing_theorem"],"ReviewLibrary.sharing")
        self.compare_slots(PULSE,receipt["definitions"][-1])
        self.assertEqual([(i["name"],i["operations"],i.get("reused",0)) for i in receipt["definitions"]],
                         [("Frames.power",10,0),("Frames.energy",40,0),("Frames.peak",42,0),("detect",58,24)])
        programs.check_proof(self.cli("verify",PULSE,"--lean").encode(),
                             (HERE/"Meaning.lean.inc").read_bytes(),"Pulse",
                             ("nonnegative","burst","unique","exact_source"))
        demo = self.cli("simulate",PULSE,HOST,HERE/"pulse.cwr").splitlines()
        self.assertIn("Ok · Pulse { energy: 131072, peak: 32768, burst: false }",demo[1])
        self.assertIn("Late (fallback, state reset)",demo[2])
        self.assertIn("energy: 50, peak: 25, burst: false",demo[3])

    def test_instructions(self):
        for path,full,used,bound in ((PULSE,82,58,146),(WINDOWS,542,248,526)):
            text = path.read_text(encoding="utf-8")
            short = self.write(text.replace(f"{bound}us",f"{bound-1}us"))
            self.assertIn("response exceeds deadline",self.cli("check",short,HOST,fail=True))
            self.assertIn(f"{full} requested · {full-used} reused · {used} retained operations",
                          self.cli("check",path,HOST))
            ordinary = self.write(text.replace("shared fn", "fn"))
            if path == PULSE:
                self.assertIn("194 us / 146 us deadline",self.cli("check",ordinary,HOST,fail=True))
                self.assertIn("7 checks",self.cli("test",ordinary,HERE/"pulse.cwt"))
            else:
                self.assertIn("exceeds 256",self.cli("check",ordinary,HOST,fail=True))
        units = review_library.check(WINDOWS)["definitions"]
        self.assertEqual((units[-1]["operations"],units[-1]["reused"]),(248,294))
        self.compare_slots(WINDOWS,units[-1])

    def test_guest(self):
        folder = self.work/"checked"
        checked = self.cli("verify",PULSE,HOST,"--emit",folder)
        self.assertIn("Origin.sharing",checked)
        self.assertIn("Origin.slots",checked)
        guest = folder/"program.wasm"
        receipt = review.review(PULSE,HOST,guest)
        self.assertEqual(receipt["sharing_theorem"],"Review.sharing")
        self.assertEqual(receipt["opcodes"],dict(begin=542,finish=55,joint=597))
        self.assertEqual(receipt["sizes"]["binary"],3396)
        self.cli("attest",PULSE,HOST,guest,"--check",folder/"Origin.lean")
        # No identity shortcut. The original source has the same outputs and
        # a long enough deadline but a different instruction sequence.
        text = PULSE.read_text(encoding="utf-8").replace("146us","194us")
        unshared = self.write(text.replace("shared fn", "fn"))
        extended = self.write(text,"extended.cw")
        other = self.work/"unshared.wasm"
        other.write_bytes(subprocess.check_output([CLI,"wasm",unshared,HOST],cwd=self.work))
        self.assertNotEqual(other.read_bytes(),guest.read_bytes())
        with self.assertRaises(review.Rejected):
            review.review(extended,HOST,other)
        stale = self.write(PULSE.read_text(encoding="utf-8")+"\n")
        self.cli("attest",stale,HOST,guest,"--check",folder/"Origin.lean",fail=True)

    @unittest.skipUnless(FULL, "the additional 248-instruction guest proof requires --full")
    def test_windows_guest(self):
        folder = self.work/"checked"
        self.assertIn("Origin.sharing",self.cli("verify",WINDOWS,HOST,"--emit",folder))
        receipt = review.review(WINDOWS,HOST,folder/"program.wasm")
        self.assertEqual(receipt["sharing_theorem"],"Review.sharing")
        self.assertEqual(receipt["opcodes"],dict(begin=2506,finish=75,joint=2581))
        self.assertEqual(receipt["sizes"]["binary"],13052)

    def test_failure_follows_the_original_assertion(self):
        for i,source in enumerate((FAULT,FAULT.replace("shared fn","fn"))):
            path = self.write(source)
            saved = self.work/f"failed-{i}.cwt"
            reason = self.cli("verify",path,"--save-case",saved,fail=True)
            self.assertIn(f"line 8 · assertion · slot {3+i}",reason)
            self.assertEqual(saved.read_text(encoding="utf-8").count("accept "),1)
            self.cli("refute",path,saved)
            self.assertEqual(review_case.check(path,saved,("agree",str(3+i)))["slot"],3+i)
            with self.assertRaises(review.Rejected):
                review_library.check(path)
            fixed = self.write(source.replace("a != b","a == b"))
            self.cli("test",fixed,saved)

    def test_forgery_and_purity(self):
        result = review.run_lean(os.environ.copy(),file=ROOT/"tools/CheckSharing.lean",timeout=600)
        self.assertEqual(result.returncode,0,result.stdout+result.stderr)
        self.assertFalse(result.stderr.strip()+result.stdout.strip())
        state = "fn one(x:bool)->bool {state v:bool=false; let was=v; v=x; return was;}"
        for src in ("shared "+state, state+" shared fn two(x:bool)->bool {let a=step one(x);return a;}",
                    "shared shared fn inc(x:i8)->i16 {return x+1;}"):
            bad = self.write(src)
            self.cli("check",bad,fail=True)
            with self.assertRaises(review.Rejected):
                review_library.check(bad)

    def test_nested_state_and_optional_output(self):
        nested = """shared fn twice(x:i8) -> i16 {
    return x+x;
}

fn delay(x:i8) -> i16 history 1 {
    state last:i16=0;
    invariant { last >= -256 }
    let out=last;
    last=twice(x);
    assert last == twice(x);
    return out;
}

fn pair(x:i8) -> [i16;2] history 1 {
    let a=step delay(x);
    let b=step delay(x);
    return [a,b];
}

entry pair every 2ms deadline 200us fallback [0;2];"""
        path = self.write(nested)
        units = review_library.check(path)["definitions"]
        self.assertEqual((units[-1]["cells"],units[-1]["reused"],units[-1]["invariants"]),(2,2,2))
        self.assertIn("Origin.sharing",self.cli("verify",path,HOST))
        opt = self.write("""shared fn divide(x:i8,y:i8)->i32? { return checked_div(x,y); }
fn run(x:i8,y:i8)->[i32?;2] { return [divide(x,y), divide(x,y)]; }
entry run deadline 500us fallback [none(i32);2];""")
        self.assertGreater(review_library.check(opt)["definitions"][-1]["reused"],0)
        self.assertIn("Origin.sharing",self.cli("verify",opt,HOST))


if __name__ == "__main__":
    unittest.main(argv=[s for s in sys.argv if s not in ("--kit","--full")],verbosity=2)
