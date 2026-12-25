"""Replay the four exports created by test_recovery_page.cjs with the native compiler."""
import sys
import tempfile
import zipfile
from pathlib import Path

from test_recovery import ROOT, HOST, PARALLEL, ENCODER, RX, DECODER, Recovery


def main():
    directory = ROOT/"tmp/screens"
    full = "--full" in sys.argv
    paths = [ENCODER, DECODER, PARALLEL, RX]
    for key, word, restart, status in (("default", 300, True, "Gap"), ("half", 3, False, "Ambiguous"),
                                       ("edge", 0, True, "Next"), ("late", 65535, True, "Fault")):
        name = f"recovery-{key}-1440.zip"
        cli = Recovery()
        with zipfile.ZipFile(directory/name) as archive, tempfile.TemporaryDirectory() as work:
            cli.work = Path(work)
            entries = ["README.txt", "local.host"]
            entries += [f"{p.stem}.{suffix}" for p in paths for suffix in ("cw", "cwr", "txt", "tsv")]
            cli.assertEqual(archive.namelist(), entries)
            cli.assertTrue(all(i.file_size <= 16384 for i in archive.infolist()))
            readme = archive.read("README.txt").decode()
            cli.assertIn("Research preview.", readme)
            cli.assertIn("did not run Lean", readme)
            host = cli.write(archive.read("local.host").decode(), "local.host")
            cli.assertEqual(host.read_bytes(), HOST.read_bytes())
            for path in paths:
                keyfile = path.stem
                code = cli.write(archive.read(path.name).decode(), path.name)
                calls = cli.write(archive.read(keyfile+".cwr").decode(), keyfile+".cwr")
                cli.assertEqual(code.read_bytes(), path.read_bytes())
                for suffix, options in [("txt", ()), ("tsv", ("--frames",))]:
                    args = ("simulate", code, host, calls, *options)
                    cli.assertIn("clockwing "+" ".join(p.name if isinstance(p, Path) else p for p in args), readme)
                    cli.assertEqual(cli.cli(*args).encode(), archive.read(keyfile+"."+suffix))
            cli.assertEqual(archive.read("varint.cwr"), f"encode({word})\n".encode())
            first = archive.read("decode.cwr").splitlines()[2]
            cli.assertTrue(first.endswith(b", true)" if restart else b", false)"))
            result = word if restart else 65535
            cli.assertTrue(archive.read("decode.txt").endswith(f"Token.Done({result})\n".encode()))
            cli.assertIn(f"Status.{status}".encode(), archive.read("receive.txt").splitlines()[1])
            # All archives carry the same four sources. Recheck their commands once.
            if full and key == "default":
                cli.cli("verify", "varint.cw", "--with", "decode.cw")
                cli.cli("verify", "parallel.cw")
                cli.cli("verify", "receive.cw")
            print(name, "matches all four native runs and their raw frames")


if __name__ == "__main__":
    main()
