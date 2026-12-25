"""Replay each two-project ZIP with the CLI and optionally the fixed checker."""
from pathlib import Path
import sys
import tempfile
import zipfile

import review
import review_group
from test_group import Group, ROOT, HERE, HOST


def main():
    directory = ROOT/"tmp/screens"
    full = "--full" in sys.argv
    if full:
        review_group.prepare()
    names = {"plan.tsv","README.txt","local.host"}
    for folder,name in (("display","pixel"),("counter","elapsed")):
        names.add(folder+"/wire.cw")
        names.update(folder+"/"+name+ext for ext in (".cw",".cwp",".cwt",".cwr"))
    for key in ("source","source-fresh","comment","contract","invalid","deadline","custom"):
        saved = directory/f"proofs-{key}-1440.zip"
        cli = Group()
        with tempfile.TemporaryDirectory() as work, zipfile.ZipFile(saved) as z:
            cli.work = Path(work)
            cli.assertEqual(sorted(z.namelist()),sorted(names))
            cli.assertTrue(all(0<i.file_size<=16384 for i in z.infolist()))
            for name in sorted(names):
                path = cli.work/"trial"/name
                path.parent.mkdir(parents=True,exist_ok=True)
                path.write_bytes(z.read(name))
            cli.assertEqual(z.read("local.host"),HOST.read_bytes())
            text = z.read("README.txt").decode()
            cli.assertIn("Research preview.",text)
            cli.assertIn("python tools/review_group.py trial/plan.tsv",text)
            for name in sorted(names):
                if "/" not in name:
                    continue
                folder,file = name.split("/")
                source = (HERE/file).read_bytes()
                if folder=="counter":
                    if key=="comment" and file=="wire.cw":
                        source = b"// Each word starts with the low byte.\n"+source
                    if key in ("contract","invalid") and file=="wire.cw":
                        claim = b"result < 65535" if key=="invalid" else b"result % 256 == lo"
                        source = source.replace(b"256 + lo }",b"256 + lo }\n        ensures { "+claim+b" }")
                    if file=="elapsed.cw" and key in ("deadline","custom"):
                        source = source.replace(b"120us",b"105us" if key=="deadline" else b"106us")
                cli.assertEqual(z.read(name),source)
            first = cli.work/"trial/display/pixel.cwp"
            second = cli.work/"trial/counter/elapsed.cwp"
            flags = ["--fresh"] if key=="source-fresh" else []
            args = ("verify",first,"--with",second,*flags)
            raw = z.read("plan.tsv")
            cli.assertEqual(raw,cli.cli(*args,"--plan").strip().encode()+b"\n")
            count = 0 if key in ("source-fresh","contract","invalid") else 4
            cli.assertEqual(raw.count(b"\treuse\t1\t"),count)
            for src in (first,second):
                reject = src==second and key=="invalid"
                cli.cli("test",src,src.with_suffix(".cwt"),fail=reject)
                late = src==second and key in ("deadline","contract")
                cost = cli.cli("check",src,cli.work/"trial/local.host",fail=late)
                if late:
                    cli.assertIn("response exceeds deadline",cost)
                if not late and not reject:
                    cli.cli("simulate",src,HOST,src.with_suffix(".cwr"))
            if key=="invalid":
                cli.assertIn("counterexample",cli.cli(*args,"--lean",fail=True))
            if full:
                if key=="invalid":
                    with cli.assertRaises(review.Rejected):
                        review_group.check([first,second],raw)
                else:
                    cli.assertEqual(review_group.check([first,second],raw)["reused"],count)
            print(key,"matches CLI and independent review" if full else "matches CLI",flush=True)


if __name__=="__main__":
    main()
