"""Reproduce the five exports from test_invariants_page.cjs with the native compiler."""
import sys
import tempfile
import zipfile
from pathlib import Path

import review
import review_case
import review_library
from test_invariants import ROOT, Invariants, variants


def main():
    directory = ROOT/"tmp/screens"
    full = "--full" in sys.argv
    if full:
        review_library.prepare()
        review_case.prepare()
    for key, code in variants().items():
        name = f"invariant-{key}-1440.zip"
        cli = Invariants()
        with zipfile.ZipFile(directory/name) as archive, tempfile.TemporaryDirectory() as work:
            cli.work = Path(work)
            entries = ["README.txt","page.cw","report.txt"]
            if key=="wrong":
                entries.append("failure.cwt")
            if key!="start":
                entries.append("trace.tsv")
            cli.assertEqual(archive.namelist(), entries)
            cli.assertTrue(all(i.file_size<=16384 for i in archive.infolist()))
            cli.assertEqual(archive.read("page.cw"), code.encode())
            cli.assertIn(b"Research preview.", archive.read("README.txt"))
            path = cli.write(code)
            saved = cli.work/"failure.cwt"
            text = cli.cli("explore",path,"--save-case",saved,fail=key in ("wrong","weak","start"))
            if key in ("wrong","weak","start"):
                text = text.split(":5:5: error: ",1)[1]
            if key=="start":
                text = text.splitlines()[0].replace(" · ", " · line 5 — ", 1)+"\n"
            if key=="wrong":
                cli.assertTrue(text.endswith(f"Saved failing test to {saved}\n"))
                text = text.split("Saved failing test to ",1)[0]
            cli.assertEqual(archive.read("report.txt"),text.encode())
            if key!="start":
                trace = cli.cli("trace",path,"--frames","select_page(true)","select_page(true)")
                cli.assertEqual(archive.read("trace.tsv"), trace.encode())
            if key=="wrong":
                cli.assertEqual(archive.read("failure.cwt"), saved.read_bytes())
                cli.cli("refute",path,saved)
                if full:
                    review_case.check(path,saved,("select_page","17"))
            else:
                cli.assertFalse(saved.exists())
                if full and key in ("working","tight"):
                    cli.cli("verify",path)
                    review_library.check(path)
                elif full:
                    cli.cli("verify",path,fail=True)
                    with cli.assertRaises(review.Rejected):
                        review_library.check(path)
            print(name,"matches native execution"+(" and independent review" if full else ""),flush=True)


if __name__=="__main__":
    main()
