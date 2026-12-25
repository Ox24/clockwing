"""Catch drift in executable language examples and the reference links."""
from pathlib import Path
from tempfile import TemporaryDirectory
from html import unescape
import json
import os
import re
import subprocess
import tomllib
import unittest

if __package__:
    from .package import check_links, local_links
else:
    from package import check_links, local_links

ROOT=Path(__file__).resolve().parents[1]
# A release kit contains the same evidence under systems/generated/.
# Prefer regenerated output during a full build, even inside a kit.
KIT = (ROOT / "SOURCE.txt").is_file() and not (ROOT / "dist").exists()
EXE = "clockwing.exe" if os.name == "nt" else "clockwing"
CLI = ROOT / EXE if KIT and (ROOT / EXE).is_file() else ROOT / "target/release" / EXE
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

    def test_structured_examples(self):
        def run(*cmd, success=True):
            p = subprocess.run([CLI, *cmd], capture_output=True, timeout=60, cwd=ROOT)
            self.assertEqual(p.returncode, int(not success), (cmd,p.stderr[:512]))
            return (p.stdout+p.stderr).decode("utf-8")
        with TemporaryDirectory() as work:
            demo=Path(work)/"demo.cw"
            suite=Path(work)/"suite.cwt"
            cases=0
            for doc in DOCS:
                blocks=re.findall(r"^\x60{3}clockwing\n([^\x60]+?)\n\x60{3}",
                                  doc.read_text(encoding="utf-8"),re.M)
                for source in blocks:
                    if not re.search(r"^(?:shared )?fn ",source,re.M):
                        continue
                    with self.subTest(doc=doc.name, source=source[:60]):
                        demo.write_bytes((source+"\n").encode())
                        self.assertIn("for every definition",run("check",demo))
                        cases+=1
                        if re.search(r"^entry ",source,re.M):
                            self.assertIn("ADMITTED",run("check",demo,WORK))
                        if doc.name!="functions.md":
                            continue
                        if "fn maximum(" in source:
                            self.assertEqual(demo.read_bytes(),(ROOT/"programs/maximum.cw").read_bytes())
                            for d in (93,94,120):
                                demo.write_bytes(source.replace("120us",f"{d}us").encode())
                                self.assertIn(f"94 us / {d} us",run("check",demo,WORK,success=d>=94))
                            demo.write_bytes(source.replace("xs[0]","0").encode())
                            run("check",demo)
                            self.assertIn("Postcondition",run("test",demo,"programs/maximum.cwt",success=False))
                        elif "fn transpose[" in source:
                            self.assertEqual(demo.read_bytes(),(ROOT/"programs/transpose.cw").read_bytes())
                            self.assertEqual(run("eval",demo,"transpose[2]([[1,2],[3,4]])").strip(),"[[1, 3], [2, 4]]")
                            self.assertIn("8 checks",run("test",demo,"programs/transpose.cwt"))
                            for d in [158,157]:
                                demo.write_bytes(source.replace("158us",f"{d}us").encode())
                                self.assertIn(f"158 us / {d} us",run("check",demo,WORK,success=d>=158))
                        elif "fn ratios(" in source:
                            self.assertEqual(run("eval",demo,"ratios([-2147483648,1,0],-1)").strip(),
                                             "[none, some(-1), some(0)]")
                        elif "fn edit(" in source:
                            self.assertEqual(demo.read_bytes(),(ROOT/"programs/edit.cw").read_bytes())
                            self.assertIn("8 checks",run("test",demo,"programs/edit.cwt"))
                            self.assertIn("216 us / 250 us",run("check",demo,WORK))
                            row=run("contract",demo,"--case","1,2,3,2,3,1")
                            self.assertEqual(row.splitlines()[-3:],["permitted\t1","program\t2","permitted\t3"])
                        elif "fn center[" in source:
                            self.assertEqual(demo.read_bytes(),(ROOT/"programs/center.cw").read_bytes())
                            self.assertEqual(run("eval",demo,"center[3]([2,-7,0])").strip(),"[3, -6, 1]")
                            self.assertIn("12 checks",run("test",demo,"programs/center.cwt"))
                            self.assertIn("144 us / 200 us",run("check",demo,WORK))
                            self.assertEqual(len(run("inspect",demo,"--rows").splitlines()),8)
                            self.assertIn("65536 admitted",run("explore",demo,"mean[1]"))
                        elif "fn segment[" in source:
                            self.assertEqual(demo.read_bytes(),(ROOT/"programs/segments.cw").read_bytes())
                            for args, result in [
                                ("[200,8,7,9],1,224", "some(Span { start: 200, stop: 208 })"),
                                ("[200,8,7,9],1,223", "none"),
                                ("[2,0,5,1],1,8", "some(Span { start: 2, stop: 2 })"),
                            ]:
                                self.assertEqual(run("eval",demo,f"segment[4]({args})").strip(),result)
                            self.assertIn("13 checks",run("test",demo,"programs/segments.cwt"))
                            for d in [300,242,241]:
                                demo.write_bytes(source.replace("300us",f"{d}us").encode())
                                self.assertIn(f"242 us / {d} us",run("check",demo,WORK,success=d>=242))
                        elif "fn transfer(" in source:
                            self.assertEqual(demo.read_bytes(),(ROOT/"programs/credit.cw").read_bytes())
                            self.assertIn("16 checks",run("test",demo,"programs/credit.cwt"))
                            witness = ("contract",demo,"--call","transfer(Request.Take(3))",
                                       "--candidate","Reply.Need(1)")
                            self.assertIn("Excluded at line 27",run(*witness))
                            self.assertIn("108 admitted contexts · 504 permitted assignments · 20736 evaluations",
                                          run("contract",demo,"--state","--finite"))
                            self.assertIn("Reply.Unavailable\n7 · Ok · Reply.Balance(1)",
                                          run("simulate",demo,WORK,"programs/credit.cwr"))
                            for d in (209,210,500):
                                demo.write_bytes(source.replace("500us",f"{d}us").encode())
                                self.assertIn(f"210 us / {d} us",run("check",demo,WORK,success=d>=210))
                            demo.write_bytes(source.replace("target == -missing","target < 0").encode())
                            self.assertIn("16 checks",run("test",demo,"programs/credit.cwt"))
                            self.assertIn("Alternative permitted",run(*witness))
                        elif "fn access(" in source:
                            self.assertEqual(demo.read_bytes(),(ROOT/"programs/slots.cw").read_bytes())
                            self.assertEqual(run("eval",demo,"access(Request.Reserve,0,0)",
                                                 "access(Request.Release,0,12)","access(Request.Release,0,0)").splitlines(),
                                             ["some(0)","some(0)","none"])
                            self.assertIn("13 checks",run("test",demo,"programs/slots.cwt"))
                            self.assertIn("352 us / 500 us",run("check",demo,WORK))
                        elif "fn prefix(" in source:
                            self.assertEqual(demo.read_bytes(),(ROOT/"programs/prefix.cw").read_bytes())
                            self.assertEqual(run("eval",demo,*(f"prefix([3,-2,7,9],{k})" for k in (3,0,4))).splitlines(),
                                             ["[3, 1, 8, 0]","[0, 0, 0, 0]","[3, 1, 8, 17]"])
                            run("eval",demo,"prefix([3,-2,7,9],5)",success=False)
                            for d in (163,164,200):
                                demo.write_bytes(source.replace("200us",f"{d}us").encode())
                                self.assertIn(f"164 us / {d} us",run("check",demo,WORK,success=d>=164))
                        elif "fn find(" in source:
                            original=(ROOT/"programs/search.cw").read_text(encoding="utf-8")
                            self.assertTrue(original.endswith(source+"\n"))
                            self.assertEqual(run("eval",demo,"find([5,1,2,1],1)","find([5,1,2,1],7)").splitlines(),
                                             ["some(1)","none"])
                            self.assertIn("224 us / 250 us",run("check",demo,WORK))
                            self.assertIn("Reused literal loads · 35",run("ir",demo))
                            self.assertIn("32768",run("explore",demo))
                        elif "fn scaled(" in source:
                            sample="Frame { samples: [8, 2, 4, 6], enabled: true }"
                            self.assertEqual(run("eval",demo,f"scaled({sample}, 0, 2)",f"scaled({sample}, 0, 0)").splitlines(),
                                             ["some(4)","none"])
                            run("eval",demo,f"scaled({sample}, 4, 2)",success=False)
                        elif "fn velocity(" in source:
                            axes=re.search(r"^test axes \{[^}]+\}",doc.read_text(encoding="utf-8"),re.M)[0]
                            suite.write_bytes(axes.encode())
                            self.assertIn("3 checks",run("test",demo,suite))
                            for activation in ("","every 1ms","sporadic 1ms"):
                                demo.write_bytes((source+"\nentry velocity "+activation+" deadline 150us fallback [0; 2];").encode())
                                self.assertIn("ADMITTED",run("check",demo,WORK))
            self.assertGreaterEqual(cases,3)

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
        base = ROOT / ("systems/generated" if KIT else "dist/systems")
        guest = base / "complete/task-0.wasm"
        self.assertIn(f"{guest.stat().st_size:,} bytes and joint cap 187",text)
        counts=(ROOT/"paper/language_counts.tex").read_text().splitlines()
        self.assertEqual(len(counts),14)
        self.assertTrue(any("Thermal & 14 & 1,372 & 82 & 52 & 134 & 2,438" in row for row in counts))
        self.assertEqual((ROOT/"output/pdf/clockwing-language.pdf").read_bytes()[:5],b"%PDF-")

    def test_paper_programs(self):
        text = (ROOT/"paper/language.tex").read_text(encoding="utf-8")
        parts = re.findall(r"\\begin\{verbatim\}\n(.*?)\n\\end\{verbatim\}", text, re.S)
        # Compare tokens after line wrapping, and use the real reader as a
        # second check. Replacing whitespace must not retokenize an example.
        def tokens(s):
            s = re.sub(r"//[^\n]*", "", s)
            return re.findall(r"\w+|\.\.=|==|<=|>=|!=|->|=>|\|\||&&|\.\.|\S", s)
        sources = [p for p in parts if re.search(r"^(?:shared )?fn ", p, re.M)]
        self.assertEqual(len(sources), 18)
        signatures = next(p for p in sources if p.startswith("fn offsets[")).split("\n\n")
        master_spans = (ROOT/"programs/segments.cw").read_text(encoding="utf-8")
        original = [line for line in master_spans.splitlines() if line.startswith("fn ")]
        self.assertEqual(len(original), 2)
        self.assertEqual(list(map(tokens,signatures)), list(map(tokens,original)))
        wrapped = master_spans
        for line, printed in zip(original, signatures):
            wrapped = wrapped.replace(line, printed)
        with TemporaryDirectory() as work:
            spans = Path(work)/"segments.cw"
            spans.write_bytes(wrapped.encode())
            self.assertIn(b"13 checks",subprocess.run(
                [CLI,"test",spans,"programs/segments.cwt"], cwd=ROOT, timeout=60, check=True,
                capture_output=True).stdout)
            for name, cue in (("maximum","fn maximum("), ("motion","fn motion("), ("search","fn find("),
                              ("prefix","fn prefix("), ("center","fn center["), ("credit","fn transfer("),
                              ("transpose","fn transpose["), ("edit","fn edit("), ("decimal","fn decimal("),
                              ("rolling","fn rolling["), ("windows","fn windows("), ("decode","fn decode(byte:"),
                              ("difference","fn difference(sample: u8")):
                with self.subTest(program=name):
                    sample = next(p for p in sources if cue in p)
                    if name == "credit":
                        sample = next(p for p in sources if "fn change(" in p)+"\n"+sample
                    folder = {"difference":"projects/trend","rolling":"projects/rolling",
                              "windows":"projects/pulse","decode":"projects/decoder",
                              "decimal":"projects/fold"}.get(name,"programs")
                    master = ROOT/folder/(name+".cw")
                    self.assertEqual(tokens(sample), tokens(master.read_text(encoding="utf-8")))
                    path = Path(work)/(name+".cw")
                    path.write_bytes((sample+"\n").encode())
                    def execute(*args):
                        return subprocess.run([CLI, *args], cwd=ROOT, timeout=60, check=True,
                                              capture_output=True).stdout
                    execute("wasm", path, WORK, Path(work)/(name+".wasm"))
                    execute("wasm", master, WORK, Path(work)/(name+"-master.wasm"))
                    self.assertEqual(path.with_suffix(".wasm").read_bytes(),
                                     (Path(work)/(name+"-master.wasm")).read_bytes())
                    execute("test", path, master.with_suffix(".cwt"))
                    if name == "transpose":
                        self.assertIn(b"158 us / 158 us deadline", execute("check",path,WORK))
                    if name == "edit":
                        call = "edit([1, 2, 3], [2, 3, 1])"
                        self.assertEqual(execute("eval",path,call).strip(), b"2")
                        self.assertIn(b"Alternative permitted",execute("contract",path,"--call",call,"--candidate","1"))
                    if name == "maximum":
                        suite = Path(work)/"signed.cwt"
                        suite.write_bytes(next(p for p in parts if p.startswith("test signed")).encode())
                        self.assertIn(b"2 checks", execute("test",path,suite))
                    if name == "credit":
                        self.assertIn(b"504 permitted assignments", execute("contract",path,"--state","--finite"))
                    if name == "search":
                        self.assertIn(b"90392 permitted assignments", execute("contract",path,"--finite"))
            fragment = next(p for p in parts if p.startswith("var n = value;"))
            encoder = (ROOT/"programs/varint.cw").read_text(encoding="utf-8")
            self.assertIn(fragment, "\n".join(line[4:] for line in encoder.splitlines()))
            arm = next(p for p in parts if p.startswith("match old {"))
            owners = (ROOT/"programs/slots.cw").read_text(encoding="utf-8")
            self.assertIn(arm, "\n".join(line[12:] for line in owners.splitlines()))
            table = (ROOT/"paper/language_programs.tex").read_text(encoding="utf-8").splitlines()
            self.assertEqual(len(table), 19)
            self.assertTrue(any("transpose & Transpose & 64 & 0 & 3,345 & 158 & 158" in x for x in table))
            self.assertTrue(any("edit & Edit distance & 93 & 39 & 4,144 & 216 & 250" in x for x in table))
            self.assertTrue(any("credit & Typed requests & 90 & 29 & 3,515 & 210 & 500" in x for x in table))
            self.assertTrue(any("segments & Buffer spans & 106 & 26 & 4,462 & 242 & 300" in x for x in table))
            self.assertTrue(any("center & Buffer centering & 57 & 2 & 3,786 & 144 & 200" in x for x in table))
            self.assertTrue(any("slots & Slot ownership & 161 & 40 & 5,112 & 352 & 500" in x for x in table))
            self.assertTrue(any("prefix & Running totals & 67 & 26 & 3,205 & 164 & 200" in x for x in table))
            self.assertTrue(any("search & First match & 97 & 35 & 3,455 & 224 & 250" in x for x in table))

    def test_paper_and_browser_replay(self):
        def read(name):
            return (ROOT / name).read_text(encoding="utf-8")
        demo = ROOT / "projects/window"
        text = read("paper/language.tex")
        parts = re.findall(r"\\begin\{verbatim\}\n(.*?)\n\\end\{verbatim\}", text, re.S)
        broken = next(s for s in parts if s.startswith("fn push("))
        regression = next(s for s in parts if s.startswith("test replay_"))
        page = read("site/index.html")
        shown = re.search(r'<pre [^>]*id="case-source"[^>]*>(.*?)</pre>', page, re.S)
        self.assertIsNotNone(shown)
        self.assertEqual(regression, unescape(shown[1]))
        self.assertEqual(regression, read("projects/window/sequence.cwt").split("\n", 1)[1].strip())
        self.assertIn(regression, read("projects/window/README.md"))
        statements = next(s for s in parts if s.startswith("ensures { after(older)"))
        for clause in statements.splitlines():
            self.assertIn(clause, read("projects/window/specified.cw"))
        for name in ("broken.cw", "fixed.cw", "specified.cw", "rails.cw", "results.cwt", "sequence.cwt"):
            subprocess.run([CLI, "fmt", demo/name, "--check"], cwd=ROOT, timeout=60, check=True, capture_output=True)
        with TemporaryDirectory() as temp:
            path, case = Path(temp)/"printed.cw", Path(temp)/"saved.cwt"
            path.write_bytes((broken+"\n").encode())
            cmd = subprocess.run([CLI,"explore",path,"--save-case",case],cwd=ROOT,
                                 timeout=60,capture_output=True)
            self.assertEqual(cmd.returncode, 1)
            self.assertIn(b"slot 10", cmd.stderr)
            # Ignore only the generated comment. The rest is executable source.
            self.assertEqual(case.read_text(encoding="utf-8").split("\n",1)[1].strip(), regression)
            for program, rc in ((path,1), (demo/"fixed.cw",0), (demo/"specified.cw",0)):
                outcome = subprocess.run([CLI,"test",program,case],cwd=ROOT,timeout=60,capture_output=True)
                self.assertEqual(outcome.returncode, rc)
                if rc:
                    self.assertIn(b"Postcondition",outcome.stderr)
            for name in ("printed","actual"):
                source = path if name == "printed" else demo/"broken.cw"
                subprocess.run([CLI,"wasm",source,WORK,Path(temp)/(name+".wasm")],
                               cwd=ROOT,timeout=60,check=True,capture_output=True)
            self.assertEqual((Path(temp)/"printed.wasm").read_bytes(),(Path(temp)/"actual.wasm").read_bytes())
        replay = json.loads(read("research/results/replay.json"))
        for value in [replay["exported"], replay["programs"], replay["unreachable"]]:
            for record in [text, read("site/roadmap.html"), read("research/README.md")]:
                self.assertIn(f"{value:,}",record)
        for i, count in enumerate(replay["calls"], 1):
            self.assertIn(f"{i} & {count:,} & {count:,} & {count:,}",text)

    def test_module_client_matches_paper_and_site(self):
        def read(name):
            return (ROOT / name).read_text(encoding="utf-8")
        def run(*cmd):
            return subprocess.run([CLI, *cmd], cwd=ROOT, timeout=60, check=True, capture_output=True).stdout
        def tokens(s):
            return re.findall(r"\w+|\.\.=|==|<=|>=|!=|->|=>|\|\||&&|\.\.|\S", s)
        text = read("paper/language.tex")
        examples = re.findall(r"\\begin\{verbatim\}\n(.*?)\n\\end\{verbatim\}", text, re.S)
        printed = next(p for p in examples if p.startswith("import Peak.measure"))
        page = re.search(r'<pre [^>]*id="module-source"[^>]*>(.*?)</pre>', read("site/index.html"), re.S)
        self.assertIsNotNone(page)
        model = read("projects/features/main.cw")
        actual = run("wasm", "projects/features/app.cwp", WORK)
        with TemporaryDirectory() as work:
            folder = Path(work)
            for name in ("app.cwp", "peak.cw", "travel.cw"):
                (folder/name).write_bytes((ROOT/"projects/features"/name).read_bytes())
            p = folder/"app.cwp"
            for client in (printed, unescape(page[1])):
                self.assertEqual(tokens(model),tokens(client))
                (folder/"main.cw").write_bytes((client+"\n").encode())
                self.assertEqual(actual,run("wasm",p,WORK))
                for suite in ("features","plateau"):
                    run("test",p,"projects/features/"+suite+".cwt")
                self.assertIn(b"196 us / 200 us",run("check",p,WORK))
            demo = next(s for s in re.findall(r"^\x60{3}clockwing\n([^\x60]+?)\n\x60{3}",
                        read("docs/functions.md"),re.M) if s.startswith("module Encoding"))
            path = folder / "digits.cw"
            path.write_bytes(demo.encode())
            self.assertEqual(run("eval",path,"pair(129,2)","Encoding.decode(129)","digit(129)").splitlines(),
                             [b"130",b"1",b"1"])
        records = json.loads(read("research/results/modules.json"))
        for key in ("ordinary_calls","timed_calls","late_outputs","at_deadline","swaps_detected"):
            for name in ("paper/language.tex","research/README.md"):
                self.assertIn(f"{records[key]:,}",read(name))
        self.assertEqual(records["pairs"],records["identical_guests"])
        self.assertEqual(records["pairs"],len(records["rows"]))
        for row in records["rows"]:
            self.assertEqual(row["a"] == row["b"],row["first_swapped_difference"] is None)
        for file in ("site/roadmap.html","docs/roadmap.md","README.md"):
            for key in ("pairs","swaps_detected"):
                self.assertIn(str(records[key]),read(file))

    def test_home_programs(self):
        page=(ROOT/"site/index.html").read_text(encoding="utf-8")
        with TemporaryDirectory() as work:
            for element, example in (("array-source","transpose"), ("sample","maximum"), ("fold-source","decimal")):
                block = re.search(r'<pre [^>]*id="'+element+r'"[^>]*>(.*?)</pre>',page,re.S)
                self.assertIsNotNone(block,element)
                shown = Path(work)/"shown.cw"
                shown.write_bytes((unescape(block[1]).strip()+"\n").encode())
                original = ROOT/("projects/fold" if example=="decimal" else "programs")/(example+".cw")
                for path, stem in [(shown,"visible"),(original,"actual")]:
                    subprocess.run([CLI,"wasm",path,WORK,Path(work)/(example+stem+".wasm")],
                                   cwd=ROOT,check=True,timeout=60,capture_output=True)
                self.assertEqual((Path(work)/(example+"visible.wasm")).read_bytes(),
                                 (Path(work)/(example+"actual.wasm")).read_bytes(),example)

    def test_independent_reader_counts(self):
        data = json.loads((ROOT/"research/results/frontends.json").read_bytes())
        accepted = sum(x["result"].startswith("accept ") for x in data["cases"])
        rejected = sum(x["result"] == "reject" for x in data["cases"])
        self.assertEqual((data["accepted"], data["rejected"]), (accepted, rejected))
        self.assertEqual(accepted + rejected, len(data["cases"]))
        text = (ROOT/"paper/language.tex").read_text(encoding="utf-8")
        self.assertIn(f"{accepted + rejected} labeled cases, including {accepted} accepted "
                      f"and {rejected} required rejections", text)

    def test_program_totals(self):
        paper=(ROOT/"paper/language.tex").read_text(encoding="utf-8")
        data=json.loads((ROOT/"research/results/programs.json").read_bytes())
        accepted=sum(x["status"]["0"] for x in data["programs"].values())
        self.assertIn(f'{data["executions"]:,} evaluations',paper)
        self.assertIn(f'{accepted:,} produced a normal status and {data["rows"]-accepted:,} a fault',paper)
        entries=json.loads((ROOT/"research/results/frontends.json").read_bytes())
        self.assertIn(f'{len(entries["cases"])} labeled cases',paper)
        self.assertIn(f'{entries["accepted"]} accepted and {entries["rejected"]} required rejections',paper)
        for record in entries["cases"]:
            if (name:=record["case"]) in data["programs"]:
                costs = dict(zip(record["definitions"],map(int,record["result"].split()[1:]),strict=True))
                entry = data["programs"][name]
                self.assertEqual(costs[entry["entry"]],entry["slots"],name)

    def test_local_limits(self):
        record = json.loads((ROOT / "research/results/local.json").read_bytes())
        text = (ROOT / "paper/language.tex").read_text(encoding="utf-8")
        groups = len(record["programs"]) * len(record["prices"]) * 3
        self.assertEqual(record["checks"], groups * 27)
        self.assertEqual(record["admitted"], groups * 8)
        self.assertEqual(record["refused"], groups * 19)
        self.assertEqual(record["native_comparisons"], len(record["programs"]) * 12)
        self.assertIn(f'{groups} groups of 27 cases', text)
        self.assertIn(f'accepted {record["admitted"]:,} and refused {record["refused"]:,}', text)
        self.assertIn(f'{record["native_comparisons"]} native comparisons', text)
        self.assertIn("node research/local.mjs --kit --check", text)
        self.assertIn(r"\code{exact\_local}", text)
        self.assertIn(r"\code{refused\_local}", text)

    def test_mixed_examples_and_evidence(self):
        def read(name):
            return (ROOT / name).read_text(encoding="utf-8")
        base = ROOT / ("events/generated" if KIT else "dist/events")
        guide = read("docs/mixed.md")
        manuscript = read("paper/language.tex")
        results = json.loads(read("research/results/mixed.json"))
        for file in ("docs/mixed.md", "research/README.md", "docs/roadmap.md",
                     "site/roadmap.html", "README.md", "paper/language.tex"):
            for key in ("calls", "comparisons"):
                self.assertIn(f"{results[key]:,}", read(file), file)
        self.assertIn(read("events/mixed.cws").strip(), guide)
        for name in ("center", "frames", "stream"):
            entry, = [l for l in listing(read("programs/"+name+".cw")) if l.startswith("entry ")]
            self.assertIn(entry, guide)
        self.assertIn("clockwing mixed events/mixed.cws --verify", read("README.md"))
        self.assertIn("clockwing mixed events/overload.cws --witness events/tie.txt --verify",
                      read("README.md"))
        self.assertIn("node research/mixed.mjs --kit --check", manuscript)
        self.assertIn("python tools/test_mixed_review.py --kit", manuscript)

        def run(*args,code=0):
            p = subprocess.run([CLI, *args], cwd=ROOT, capture_output=True, timeout=60)
            self.assertEqual(p.returncode, code, p.stdout+p.stderr)
            return p.stdout.decode().replace("\r\n","\n").strip()

        import hashlib
        with TemporaryDirectory() as work:
            for name,record in (("mixed","mixed"), ("overload","miss")):
                review = json.loads(read(f"research/results/{record}-review.json"))
                folder = base / name
                manifest = ROOT / "events" / (name+".cws")
                self.assertEqual(hashlib.sha256(manifest.read_bytes()).hexdigest(),
                                 review["manifest_sha256"])
                for i,job in enumerate(review["tasks"]):
                    source = manifest.parent / job["source"]
                    profile = manifest.parent / job["profile"]
                    guest = folder / f"task-{i}.wasm"
                    for key,path in (("source",source), ("profile",profile), ("binary",guest)):
                        self.assertEqual(hashlib.sha256(path.read_bytes()).hexdigest(),job["sha256"][key])
                    out = Path(work) / f"{name}-{i}.wasm"
                    run("wasm", source, profile, out)
                    self.assertEqual(out.read_bytes(), guest.read_bytes())
                    if job["profile"] == "offset.host":
                        # Only change the phase. The old guest is now invalid
                        # even though the source and all service costs match.
                        alternate = Path(work) / "zero.host"
                        alternate.write_bytes(profile.read_bytes().replace(b"phase 200",b"phase 0"))
                        other = Path(work) / "zero.wasm"
                        run("wasm", source, alternate, other)
                        self.assertEqual(len(other.read_bytes()),len(guest.read_bytes()))
                        self.assertEqual(sum(a!=b for a,b in zip(other.read_bytes(),guest.read_bytes())),1)
                        self.assertEqual(other.read_bytes(),(ROOT / ("programs/generated" if KIT else
                            "dist/programs") / "frames/direct.wasm").read_bytes())
                if name == "mixed":
                    schedule = run("mixed",manifest)
                    self.assertEqual(schedule,read(folder/"schedule.txt").strip())
                    self.assertEqual(run("mixed",manifest,"--simulate","events/mixed.txt"),
                                     read(folder/"timeline.txt").strip())
                    rows = re.findall(r"Start ≤ (\d+) / \d+ ns · service ≤ (\d+) ns\n"
                                      r"Response ≤ (\d+) / (\d+) ns",schedule)
                    self.assertEqual(len(rows),3)
                    for i,(start,service,response,deadline) in enumerate(rows):
                        self.assertEqual(int(service),results["service"][i])
                        self.assertEqual(int(start)+int(service),int(response))
                        row = [f"{int(v):,}" for v in (service,start,response,deadline)]
                        self.assertIn(" & ".join(row),manuscript)
                        self.assertIn(" | ".join(row),guide)
                else:
                    run("mixed",manifest,code=1)
                    trace = ROOT / "events/tie.txt"
                    self.assertEqual(hashlib.sha256(trace.read_bytes()).hexdigest(),
                                     review["trace_sha256"])
                    miss = run("mixed",manifest,"--witness",trace)
                    self.assertEqual(miss,read(folder/"miss.txt").strip())
                    self.assertIn("at least 2 ns",miss)
                    self.assertIn("200,002",guide)
                    self.assertIn("200,002",manuscript)

    def test_history_contracts_and_delivery(self):
        def read(name):
            return (ROOT / name).read_text(encoding="utf-8")
        folder = ROOT / ("projects/trend/generated" if KIT else "dist/trend")
        manuscript = read("paper/language.tex")
        self.assertIn("ClockwingHorizon",read("proofs/Retention.lean"))
        for claim in ("node research/retention.mjs --kit --check",
                      "node research/lineage.mjs --kit --check","python tools/test_retention.py --kit"):
            self.assertIn(claim, manuscript)
        history = json.loads(read("research/results/retention.json"))
        lineage = json.loads(read("research/results/lineage.json"))
        for doc in ("README.md","docs/roadmap.md","site/roadmap.html","research/README.md",
                    "paper/language.tex"):
            for count in (history["decisions"],history["accepted"],history["conservative"],
                          lineage["jobs"],lineage["traces"]):
                self.assertIn(f"{count:,}", read(doc), doc)
        cases = history["conservative_cases"]
        self.assertEqual(len(cases),history["conservative"])
        self.assertEqual(sum(r["update_relation"]=="equal" for r in cases),17)
        self.assertEqual(sum(r["update_relation"]=="complementary" for r in cases),4)
        self.assertEqual(history["incorrect"],0)
        self.assertEqual(sum(lineage[k] for k in ("good","invalid","sequence")),lineage["jobs"])
        for n in ("first","second"):
            self.assertEqual((folder/(n+".csv")).read_text(encoding="utf-8").splitlines(),
                             lineage["examples"][n])
        home = read("site/history.html")
        for marker,file in (("listing","difference.cw"),("manifest","trend.route")):
            shown = unescape(re.search(r'<pre [^>]*id="'+marker+r'"[^>]*>(.*?)</pre>',home,re.S)[1])
            original = read("projects/trend/"+file).strip()
            self.assertEqual(shown,original)
            if marker == "listing":
                for doc in ("README.md","docs/history.md","docs/functions.md"):
                    self.assertIn(original,read(doc))
        graphics = re.findall(r"\\includegraphics(?:\[[^\]]*\])?\{figures/(language-[^}]+\.pdf)\}", manuscript)
        self.assertCountEqual(graphics, [p.name for p in (ROOT/"paper"/"figures").glob("language-*.pdf")])
        self.assertEqual(manuscript.count(r"\includegraphics"), len(graphics))
        self.assertEqual(len(graphics), 12)
        self.assertIn("twelve vector figures", read("paper/README.md"))

    def test_typed_folds(self):
        def read(name):
            return (ROOT/name).read_text(encoding="utf-8")
        records = json.loads(read("research/results/folds.json"))
        paper = read("paper/language.tex")
        guide = read("docs/folds.md")
        self.assertIn('theorem ordered', read("proofs/Iterations.lean"))
        self.assertIn('theorem digits_back', read("projects/fold/Meaning.lean.inc"))
        self.assertIn('theorem advance', read("projects/fold/Meaning.lean.inc"))
        self.assertIn('"fold" binder "with" name ":" type "=" expression',read("docs/syntax.md"))
        for app in ("decimal","cheapest"):
            self.assertIn(read("projects/fold/"+app+".cw").strip(),guide)
        labels = {"decimal":"Decimal digits","cheapest":"First minimum","advance":"128 increments",
                  "bounds":"Signed endpoints","guarded":"Guarded call"}
        self.assertEqual(len(labels), records["pairs"])
        self.assertEqual(len(labels), records["same_guest"])
        self.assertEqual(set(labels),{r["name"] for r in records["rows"]})
        self.assertEqual(records["lean_guests"], 2*len(labels))
        self.assertEqual(records["refused_sources"],13)
        for row in records["rows"]:
            self.assertEqual(row["fold"], row["loop"])
            item = row["fold"]
            self.assertEqual(item["response_us"],30+2*item["slots"])
            values = [row["cases"],item["slots"],item["bytes"],item["response_us"]]
            self.assertIn(labels[row["name"]]+" & "+" & ".join(f"{n:,}" for n in values),paper)
        pairs = sum(2*r["cases"] for r in records["rows"])
        self.assertEqual(pairs,records["successful"]+records["assertions"])
        self.assertEqual(records["late"],records["programs"])
        for doc in ("paper/language.tex","research/README.md"):
            raw=read(doc)
            self.assertIn(f'{pairs+2*records["programs"]:,}', raw)
            for cmd in ("python tools/test_folds.py --kit --full","node research/folds.mjs --kit --check"):
                self.assertIn(cmd,raw,doc)
        for doc in ("paper/language.tex","research/README.md","docs/folds.md","README.md",
                    "site/roadmap.html","docs/roadmap.md"):
            for key in ("successful","assertions"):
                self.assertIn(f"{records[key]:,}",read(doc),doc)

    def test_scoped_restart(self):
        def read(name):
            return (ROOT/name).read_text(encoding="utf-8")
        website = read("site/recovery.html")
        home = read("site/index.html")
        source = read("projects/decoder/decode.cw")
        self.assertIn(source.strip(),read("docs/recovery.md"))
        for page,key in ((website,"listing"),(home,"restart-source")):
            block = re.search(r'<pre [^>]*id="'+key+r'"[^>]*>(.*?)</pre>',page,re.S)
            self.assertIn(unescape(block[1]),source)
        self.assertIn('href="recovery.html"',home)
        self.assertIn('href="recovery.html"',read("site/roadmap.html"))
        self.assertIn('data-branch="parent"',website)
        self.assertIn('data-event="late"',website)
        self.assertIn("restart if",read("docs/syntax.md"))
        self.assertIn("theorem round_trip",read("projects/decoder/RoundTrip.lean.inc"))
        self.assertIn("theorem generations",read("projects/recovery/Receiver.lean.inc"))
        self.assertIn("theorem composed",read("projects/recovery/Link.lean.inc"))
        self.assertTrue((ROOT/"paper/figures/language-recovery.pdf").read_bytes().startswith(b"%PDF-"))
        decoder = json.loads(read("research/results/decoder.json"))
        channels = json.loads(read("research/results/recovery.json"))
        delivery = json.loads(read("research/results/mailbox-recovery.json"))
        self.assertEqual(delivery["baseline"]["sha256"],channels["guests"]["receive"]["sha256"])
        self.assertNotEqual(delivery["baseline"]["sha256"],delivery["endpoints"]["receive"]["sha256"])
        self.assertEqual(sum(channels["resumed"].values()),channels["paths"])
        self.assertEqual(sum(channels["serial"].values()),channels["serial_pairs"])
        self.assertEqual(sum(decoder["widths"]),decoder["values"])
        for doc in ("paper/language.tex","research/README.md"):
            raw=read(doc).replace("\\\n    ","").replace("\\\n","")
            for n in [sum(decoder["terminal"].values()),decoder["guest_reads"],
                      sum(channels["calls"].values()),channels["paths"],delivery["pair_checks"],
                      delivery["single_checks"],delivery["max_us"]["recovery"]]:
                self.assertIn(f"{n:,}",raw,doc)
            for cmd in ("python tools/test_recovery.py --kit --full",
                        "node research/decoder.mjs --kit --check",
                        "node research/recovery.mjs --kit --check",
                        "node research/mailbox-recovery.mjs --kit --check"):
                self.assertIn(cmd,raw,doc)
        for doc in ("README.md","docs/roadmap.md","site/roadmap.html"):
            raw=read(doc)
            for n in [decoder["values"],channels["paths"]]:
                self.assertIn(f"{n:,}",raw,doc)
        work = json.loads(read("research/results/group-work.json"))
        version = re.search('^version = "([^"]+)"', read("Cargo.toml"),re.M)[1]
        self.assertEqual(work["version"],version)
        self.assertEqual(work["work"]["inputs"],json.loads(read("research/results/group-trials.json"))["work"]["inputs"])
        self.assertIn('restart if first',read("docs/functions.md"))
        self.assertIn('test_recovery.py --kit --full',read("docs/verification.md"))

    def test_state_invariants(self):
        def read(name):
            return (ROOT / name).read_text(encoding="utf-8")
        data = json.loads(read("research/results/invariants.json"))
        for key in ("native","lean","byte_comparisons"):
            self.assertEqual(data[key],data["programs"])
        for key in ("inductive","refuted","unreachable"):
            self.assertEqual(sum(r[key] for r in data["per_set"]),data[key])
        self.assertEqual(sum(data[k] for k in ("inductive","refuted","unreachable")), data["programs"])
        self.assertEqual(data["first_call"]+data["second_call"], data["refuted"])
        for doc in ("README.md","docs/roadmap.md","site/roadmap.html","docs/invariants.md",
                    "paper/language.tex","research/README.md"):
            for key in ("programs","inductive","refuted"):
                self.assertIn(f"{data[key]:,}",read(doc), doc)
        total = sum(data[k] for k in ("guest_ok","guest_postcondition","invalid","late"))
        for doc in ("docs/invariants.md","paper/language.tex","research/README.md"):
            self.assertIn(f"{total:,}",read(doc),doc)
        for command in ("node research/invariants.mjs --kit --check",
                        "python tools/test_invariants.py --kit"):
            self.assertIn(command,read("paper/language.tex"))
        page = read("site/invariants.html")
        listed = re.search(r'<pre [^>]*id="listing"[^>]*>(.*?)</pre>',page,re.S)[1]
        self.assertEqual(unescape(listed),read("projects/rolling/page.cw").strip())
        for example in ("rolling","rails"):
            self.assertIn(read(f"projects/rolling/{example}.cw").strip(),read("docs/invariants.md"))
        self.assertIn("invariants.html",read("site/index.html"))
        self.assertIn("invariants.html",read("site/roadmap.html"))
        self.assertIn("theorem protected_file",read("proofs/Clockwing/GuestState.lean"))
        self.assertIn("theorem certified",read("proofs/Invariants.lean"))

    def test_pure_sharing(self):
        def read(name):
            return (ROOT / name).read_text(encoding="utf-8")
        data = json.loads(read("research/results/sharing.json"))
        rows = data["rows"]
        self.assertEqual(len(rows), data["pairs"])
        self.assertEqual(len({(r["kind"],r["key"]) for r in rows}),data["pairs"])
        self.assertEqual(data["byte_comparisons"],2*len(rows))
        self.assertEqual(sum(r["shifted"] for r in rows),data["shifted_first_failures"])
        self.assertEqual(sum(r["faults"] for r in rows)*2,data["rejected"])
        self.assertEqual(sum(r["old"]>r["retained"] for r in rows),data["smaller"])
        self.assertEqual(sum(r["old_sha256"]==r["new_sha256"] for r in rows),data["unchanged_guests"])
        self.assertEqual(sum(data[k] for k in ("normal","assertion","late","invalid")),data["timed"])
        for i,k in enumerate(("old","retained")):
            self.assertEqual(sum(30+2*r[k]<=80 for r in rows),data["admitted_at_80us"][i])
        for doc in ("README.md","docs/sharing.md","docs/roadmap.md","site/roadmap.html",
                    "paper/language.tex","research/README.md"):
            for key in ("pairs","timed"):
                self.assertIn(f"{data[key]:,}",read(doc), doc)
        for doc in ("docs/sharing.md","paper/language.tex","research/README.md"):
            for cmd in ("node research/sharing.mjs --kit --check","python tools/test_sharing.py --kit --full"):
                self.assertIn(cmd,read(doc))
            self.assertIn(f'{data["shifted_first_failures"]:,}',read(doc))
        for name in ("pulse","windows"):
            self.assertIn(read(f"projects/pulse/{name}.cw").strip(),read("docs/sharing.md"))
        self.assertIn("theorem preserved",read("proofs/Clockwing/GuestSharing.lean"))
        self.assertIn("theorem histories",read("proofs/Sharing.lean"))
        self.assertIn("theorem exact_source",read("projects/pulse/Meaning.lean.inc"))
        home = read("site/index.html")
        shown = re.search(r'<pre [^>]*id="shared-source"[^>]*>(.*?)</pre>',home,re.S)[1]
        self.assertEqual(unescape(shown).strip(),read("projects/pulse/pulse.cw").split("\nimport ")[0].strip())
        self.assertIn("editor.html?example=pulse&amp;panel=ir",home)
        table = subprocess.run([CLI,"ir","projects/pulse/pulse.cw","--slots"],cwd=ROOT,
                               check=True,timeout=60,capture_output=True).stdout.splitlines()
        self.assertEqual(len(table),83)
        self.assertEqual(table[40].split(b"\t")[:6],[b"39",b"8",b"8",b"3",b"14",b"Frames.power"])
        self.assertEqual(len({line.split(b"\t")[1] for line in table[1:]}),58)
        self.assertTrue((ROOT/"paper/figures/language-sharing.pdf").read_bytes().startswith(b"%PDF-"))

    def test_grouped_proofs(self):
        def read(name):
            return (ROOT / name).read_text(encoding="utf-8")
        data = json.loads(read("research/results/reuse.json"))
        dist = data["assigned_histogram"]
        self.assertEqual(sum(dist.values()),data["pairs"])
        self.assertEqual(sum(int(k)*v for k,v in dist.items()),data["assignments"])
        self.assertEqual(data["pairs"],data["entry_attempts_rejected"])
        self.assertEqual(data["calls"],sum(data[k] for k in ("successful","invalid","late")))
        self.assertEqual(data["approved_pairs"],data["same_guests"]-data["same_guest_no_reuse"]+
                         data["distinct_with_reuse"])
        self.assertEqual(data["assignments"],120)
        trials = json.loads(read("research/results/group-trials.json"))
        self.assertEqual(len(trials["pairs"]),6)
        for doc in ("README.md","docs/reuse.md","docs/roadmap.md","site/roadmap.html",
                    "paper/language.tex","research/README.md"):
            for key in ("pairs","calls","assignments","equal_images"):
                self.assertIn(f"{data[key]:,}",read(doc), doc)
        for doc in ("docs/reuse.md","paper/language.tex","research/README.md"):
            for cmd in ("node research/reuse.mjs --kit --check","python tools/test_group.py --kit --full",
                        "python research/groups.py --kit --check"):
                self.assertIn(cmd,read(doc))
        for page,key,filename in (("index","elapsed-source","elapsed"),("proofs","listing","wire")):
            block = re.search(r'<pre [^>]*id="'+key+r'"[^>]*>(.*?)</pre>',read(f"site/{page}.html"),re.S)
            self.assertEqual(unescape(block[1]).strip(),read(f"projects/wire/{filename}.cw").strip())
        self.assertIn('href="proofs.html"',read("site/roadmap.html"))
        self.assertIn('href="proofs.html"',read("site/index.html"))
        self.assertIn("theorem transfer",read("proofs/Reuse.lean"))
        self.assertIn("theorem checked",read("proofs/GroupReview.lean"))
        self.assertIn("theorem elapsed",read("projects/wire/Meaning.lean.inc"))
        self.assertTrue((ROOT/"paper/figures/language-reuse.pdf").read_bytes().startswith(b"%PDF-"))
        with TemporaryDirectory() as work:
            folder=Path(work)
            row=re.search(r"\\begin\{verbatim\}\n(import Wire\.words;.*?)\n\\end\{verbatim\}",
                          read("paper/language.tex"),re.S)[1]
            self.assertEqual(row.split(),read("projects/wire/elapsed.cw").split())
            for name in ("wire.cw","elapsed.cwp"):
                (folder/name).write_bytes((ROOT/"projects/wire"/name).read_bytes())
            (folder/"elapsed.cw").write_bytes((row+"\n").encode())
            def run(*cmd):
                return subprocess.run([CLI,*cmd],cwd=ROOT,capture_output=True,timeout=60,check=True).stdout
            second=folder/"elapsed.cwp"
            original=ROOT/"projects/wire/elapsed.cwp"
            self.assertIn(b"8 checks",run("test",second,original.with_suffix(".cwt")))
            self.assertEqual(run("wasm",second,WORK),run("wasm",original,WORK))
            plan=run("verify","projects/wire/pixel.cwp","--with",second,"--plan")
            self.assertEqual(plan.count(b"\treuse\t1\t126\t4"),4)

    def test_release_and_roadmap(self):
        def read(name):
            return (ROOT / name).read_text(encoding="utf-8")

        version = tomllib.loads(read("Cargo.toml"))["package"]["version"]
        package = next(p for p in tomllib.loads(read("Cargo.lock"))["package"] if p["name"] == "clockwing")
        self.assertEqual(package["version"], version)
        self.assertEqual(json.loads(read("editors/vscode/package.json"))["version"], version)
        self.assertIn(f'version: "{version}"', read("CITATION.cff").splitlines())
        for script in ("run", "project", "events", "mixed", "history", "invariants", "proofs", "evidence"):
            self.assertIn(version, read(f"site/{script}.js"), script)
        for name in ("index", "core", "lab", "editor", "project", "studies", "roadmap"):
            self.assertIn(version, read(f"site/{name}.html"), name)
        for file in ("paper/README.md", "paper/language.tex", "paper/language-citation.bib"):
            self.assertIn(version, read(file), file)
        roadmap = read("docs/roadmap.md")
        site = read("site/roadmap.html")
        readme = read("README.md")
        for text in (site, roadmap, readme):
            self.assertIn("https://github.com/Ox24/clockwing/releases/tag/v" + version, text)
        self.assertIn("## Released in " + version, roadmap)
        target = re.search(r"^## Next milestone · (\d+\.\d+\.\d+)$", roadmap, re.M)
        self.assertIsNotNone(target)
        future = target[1]
        self.assertGreater(tuple(map(int, future.split("."))), tuple(map(int, version.split("."))))
        self.assertIn("Next · " + future, readme)
        self.assertIn("Target " + future, site)
        self.assertIn('href="roadmap.html"', read("site/index.html"))
        self.assertIn("docs/roadmap.md", readme)
        self.assertIn("docs/roadmap.md", site)

    def test_internal_links(self):
        for file in DOCS:
            for path in local_links(file.read_text(encoding="utf-8")):
                self.assertTrue((file.parent/path).exists(),f"{file.name} links to {path}")

    def test_kit_link_check_distinguishes_calls_from_destinations(self):
        sample = (
            "Try `center[3]([2,-7,0])` and ``read[2](x)``.\n"
            "```clockwing\nfn f() -> u8 {return get_at[1]([0]);}\n```\n"
            "~~~sh\nclockwing eval p.cw 'center[2]([1,0])'\n~~~\n"
            "[`center[3]`](programs/center.cw) [guide](docs/read.md#calls)\n"
            "[site](https://example.net/) [topic](#local) ![logo](logo.svg?raw=1)"
        )
        self.assertEqual(list(local_links(sample)), ["programs/center.cw", "docs/read.md", "logo.svg"])
        kit = {"README.md": sample.encode(), "programs/center.cw": b"", "docs/read.md": b"", "logo.svg": b""}
        check_links(kit)
        del kit["programs/center.cw"]
        with self.assertRaisesRegex(RuntimeError, "programs/center.cw"):
            check_links(kit)


if __name__=="__main__":
    unittest.main(verbosity=2)
