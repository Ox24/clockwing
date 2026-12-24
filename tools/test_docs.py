"""Catch drift in executable language examples and the reference links."""
from pathlib import Path
from tempfile import TemporaryDirectory
import os
import re
import subprocess
import unittest

ROOT=Path(__file__).resolve().parents[1]
CLI=ROOT/"target/release"/("clockwing.exe" if os.name=="nt" else "clockwing")
DOCS=[ROOT/"README.md",*sorted((ROOT/"docs").glob("*.md")),
      *[ROOT/name/"README.md" for name in ("research","paper","validation")]]
WORK=ROOT/"profiles/local.host"


def listing(s):
    return [t.strip() for t in s.splitlines() if t.strip() and not t.lstrip().startswith("#")]


class Examples(unittest.TestCase):
    def run_task(self,text,work):
        path=work/"demo.cw"
        path.write_bytes((text.strip()+"\n").encode())
        def run(*args,code=0):
            p=subprocess.run([CLI,*args],capture_output=True,timeout=60)
            self.assertEqual(p.returncode,code,p.stdout+p.stderr)
            return p.stdout.decode()
        return run("check",path,WORK)

    def test_examples(self):
        names=set()
        with TemporaryDirectory() as work:
            for file in DOCS:
                parts=re.findall(r"^\x60{3}(?:text|clockwing|cw)?\n([^\x60]+?)\n\x60{3}",
                                 file.read_text(encoding="utf-8"),re.M)
                for text in parts:
                    name=re.search(r"^task ([A-Za-z0-9_]+) period ",text,re.M)
                    if text.startswith(("task ","block ")) and name:
                        with self.subTest(file=file.name,task=name[1]):
                            self.assertIn("ADMITTED",self.run_task(text,Path(work)))
                            names.add(name[1])
            self.assertTrue({"Thermal","Level","Limit","Gate","Ready","Settle"}<=names)
            full=(ROOT/"paper/examples/complete.cw").read_text(encoding="utf-8")
            self.assertIn("90 us / 200 us",self.run_task(full,Path(work)))

    def test_paper(self):
        text=(ROOT/"paper/language.tex").read_text(encoding="utf-8")
        parts=re.findall(r"\\begin\{verbatim\}\n(.*?)\n\\end\{verbatim\}",text,re.S)
        for label,file in [("task Thermal","examples/thermal.cw"),("block Confirm","blocks/merge.cw"),
                           ("block Dwell","blocks/pair.cw"),("supply 5000","systems/control.cws"),
                           ("ensures temp > 55","paper/examples/complete.cw")]:
            sample=next(p for p in parts if p.startswith(label))
            expected="\n".join(listing((ROOT/file).read_text(encoding="utf-8")))
            self.assertIn(sample,expected)
        guest=ROOT/"dist/systems/complete/task-0.wasm"
        self.assertIn(f"{guest.stat().st_size:,} bytes and joint cap 187",text)
        counts=(ROOT/"paper/language_counts.tex").read_text().splitlines()
        self.assertEqual(len(counts),14)
        self.assertTrue(any("Thermal & 14 & 1,372 & 82 & 52 & 134 & 2,438" in row for row in counts))
        self.assertEqual((ROOT/"output/pdf/clockwing-language.pdf").read_bytes()[:5],b"%PDF-")

    def test_internal_links(self):
        for file in DOCS:
            for path in re.findall(r"\]\(([^ )]+)\)",file.read_text(encoding="utf-8")):
                if ":" not in path and not path.startswith("#"):
                    self.assertTrue((file.parent/path.split("#")[0]).exists(),f"{file.name} links to {path}")


if __name__=="__main__":
    unittest.main(verbosity=2)
