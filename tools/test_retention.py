"""Check history contracts, including the independent source reader and real reset paths."""
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

import review
import review_library

ROOT = review.ROOT
KIT = "--kit" in sys.argv
CLI = ROOT / ("" if KIT else "target/release") / ("clockwing.exe" if os.name == "nt" else "clockwing")
HOST = ROOT / "profiles/local.host"
DELAY = ROOT / "projects/delay"
TREND = ROOT / "projects/trend"
RESTART = ROOT / "projects/restart"


class Retention(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        review_library.prepare()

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

    def test_sized_windows_and_deadline(self):
        path = DELAY / "delay.cw"
        code = path.read_text(encoding="utf-8")
        self.assertIn("7 checks", self.cli("test",path,DELAY/"delay.cwt"))
        self.assertIn("76 us / 150 us", self.cli("check",path,HOST))
        declared = self.cli("verify",path)
        self.assertEqual(declared.count("LibraryProof.retained"),8)
        checked = review_library.check(path)
        self.assertEqual([(i["name"], i.get("history")) for i in checked["definitions"]],
                         [(f"delay[{n}]",n) for n in range(1,9)])
        for n in range(1,9):
            chosen = code.replace("delay[3]", f"delay[{n}]")
            narrowed = self.write(chosen.replace("history N","history N - 1"))
            self.assertIn(f"history {n}", self.cli("check",narrowed,HOST,fail=True))
            for version, label in ((chosen, "declared.wasm"),(chosen.replace(" history N",""),"plain.wasm")):
                self.cli("wasm", self.write(version), HOST, f"{n}-{label}")
            self.assertEqual((self.work/f"{n}-declared.wasm").read_bytes(),
                             (self.work/f"{n}-plain.wasm").read_bytes())
        narrow = self.write(code.replace("history N","history N - 1"))
        self.assertIn("history 1", self.cli("check",narrow,fail=True))
        self.assertIn("history 3", self.cli("check",narrow,HOST,fail=True))
        with self.assertRaises(review.Rejected):
            review_library.check(narrow)
        self.assertIn("76 us / 76 us", self.cli("check",self.write(code.replace("150us","76us")),HOST))
        self.assertIn("76 us / 75 us", self.cli("check",self.write(code.replace("150us","75us")),HOST,fail=True))

    def test_success_and_reset_have_different_meanings(self):
        path = RESTART / "restart.cw"
        self.assertIn("12 checks",self.cli("test",path,RESTART/"restart.cwt"))
        self.assertIn("222 us / 250 us",self.cli("check",path,HOST))
        rows = self.cli("simulate",path,HOST,RESTART/"loss.cwr").strip().splitlines()
        self.assertEqual(len(rows),8)
        self.assertEqual([x.split(" · ")[2] for x in rows],
                         ["Trend."+k for k in ("Unknown","Rising","Unknown","Unknown","Rising",
                                                "Unknown","Unknown","Stable")])
        self.assertEqual([x.split(" · ")[1].split(" ")[0] for x in rows],
                         ["Ok","Ok","Sequence","Ok","Ok","Late","Ok","Ok"])
        verified = self.cli("verify",path)
        self.assertEqual(verified.count("LibraryProof.retained"),3)
        declaration = review_library.check(path)
        self.assertEqual([u["history"] for u in declaration["definitions"]],[1,0,1])
        code = path.read_text(encoding="utf-8")
        self.assertIn("222 us / 222 us",self.cli("check",self.write(code.replace("250us","222us")),HOST))
        self.assertIn("222 us / 221 us",self.cli("check",self.write(code.replace("250us","221us")),HOST,fail=True))

    def test_zero_and_maximum_depth(self):
        # The argument name and the function name are both ordinary identifiers here.
        sample = """fn history(history: i8) -> i16 history 0 {
            state old: i8 = 0;
            let response = old - old;
            old = history;
            return response;
        }
        """
        line = (DELAY/"delay.cw").read_text(encoding="utf-8")
        line = line.replace("1..=8","16..=16").replace("delay[3]","delay[16]")
        path = self.write(sample+line)
        self.assertIn("history 0", self.cli("inspect", path))
        self.assertIn("history 16", self.cli("inspect", path))
        result = review_library.check(path)
        self.assertEqual([i["history"] for i in result["definitions"]],[0,16])
        for bad in (sample.replace("old - old", "old - history"),
                    sample.replace("history 0","history 17"),
                    line.replace("history N","history 15")):
            path = self.write(bad)
            self.cli("check",path,fail=True)
            with self.assertRaises(review.Rejected):
                review_library.check(path)

    def test_private_declaration_must_be_checked_in_its_own_right(self):
        # The unused private helper overclaims. The result of public() is independent.
        code = """module Chain {
            fn previous(x: u8) -> u8 history 0 {
                state old: u8 = 0;
                let output = old;
                old = x;
                return output;
            }
            export fn public(x: u8) -> u8 history 0 { return x; }
        }
        import Chain.public as call;
        fn identity(x: u8) -> u8 history 0 { return call(x); }
        entry identity every 1ms deadline 100us fallback 0;
        """
        path = self.write(code)
        self.assertIn("ADMITTED", self.cli("check",path,HOST))
        self.assertIn("Chain.previous",self.cli("check",path,fail=True))
        with self.assertRaises(review.Rejected):
            review_library.check(path)
        good = self.write(code.replace("history 0","history 1",1))
        checked = review_library.check(good)
        self.assertEqual([(u["name"],u["history"]) for u in checked["definitions"]],
                         [("Chain.previous",1),("Chain.public",0),("identity",0)])

    def test_lineage_and_contracts_across_nodes(self):
        path = TREND/"trend.route"
        for name in ("first","second","lost"):
            trace = TREND/(name+".trace")
            jobs = self.cli("route",path,"--lineage",trace).splitlines()
            replay = self.cli("route",path,"--replay",trace).splitlines()
            self.assertEqual([",".join(row.split(",")[:11]) for row in jobs], replay)
            if name=="lost":
                self.assertIn("difference,4,3200,6,5,-,-,-,Sequence,0,0,3213,3253,-,-,-,-",jobs)
                self.assertIn("classify,4,4410,5,5,7,978,978,Ok,3,0,4423,4515,7,7,978,978",jobs)
            else:
                self.assertEqual(jobs[-1].split(",")[9], "3" if name=="first" else "2")
                self.assertTrue(jobs[-1].endswith("2423,2515,1,3,1978,978"))
        for original in TREND.iterdir():
            if original.suffix in (".cw",".host",".route"):
                (self.work/original.name).write_bytes(original.read_bytes())
        source = (TREND/"difference.cw").read_bytes()
        (self.work/"difference.cw").write_bytes(source.replace(b"history 1",b"history 0"))
        self.assertIn("cannot establish history 0",self.cli("route","trend.route",fail=True))


if __name__ == "__main__":
    unittest.main(argv=[s for s in sys.argv if s!="--kit"],verbosity=2)
