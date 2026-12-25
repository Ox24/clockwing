"""Release tests use tiny local fixtures. No downloaded program runs."""
from io import BytesIO
from pathlib import Path
import tarfile
from tempfile import TemporaryDirectory
import unittest
from warnings import catch_warnings, simplefilter
import zipfile

if __package__:
    from . import build_record, check_release
else:
    import build_record, check_release


class BuildRecord(unittest.TestCase):
    def setUp(self):
        work = TemporaryDirectory()
        self.addCleanup(work.cleanup)
        self.root = Path(work.name)
        for name in (*build_record.FIXED, *("tools/"+s for s in build_record.TOOLS),
                     "proofs/Isolation.lean", "src/a.rs", "site/compiler.wasm",
                     "site/examples.json", "dist/blocks/merge/Expansion.lean",
                     "dist/blocks/merge/direct.wasm", "dist/devices/rank/Tracking.lean"):
            p = self.root / name
            p.parent.mkdir(parents=True, exist_ok=True)
            p.write_bytes(b"fixture")

    def test_require_complete_build_and_stable_sources(self):
        with self.assertRaises(RuntimeError):
            build_record.check(self.root)
        before = build_record.begin(self.root)
        with self.assertRaises(RuntimeError):
            build_record.check(self.root)
        (self.root/"proofs/Isolation.lean").write_bytes(b"new")
        with self.assertRaisesRegex(RuntimeError, "Isolation"):
            build_record.finish(self.root, before)
        with self.assertRaises(RuntimeError):
            build_record.check(self.root)

    def test_detect_changed_compiler_inputs_and_proof_products(self):
        build_record.finish(self.root, build_record.begin(self.root))
        build_record.check(self.root)
        for name in ("proofs/Isolation.lean", "src/a.rs", "site/compiler.wasm", "tools/build.py",
                     "dist/blocks/merge/Expansion.lean", "dist/blocks/merge/direct.wasm",
                     "dist/devices/rank/Tracking.lean"):
            with self.subTest(name=name):
                f = self.root/name
                f.write_bytes(b"new")
                with self.assertRaisesRegex(RuntimeError, name):
                    build_record.check(self.root)
                f.write_bytes(b"fixture")
        (self.root/"dist/public").mkdir()
        (self.root/"dist/public/compiler.wasm").write_bytes(b"assembled separately")
        build_record.check(self.root)
        (self.root/"proofs/extra.lean").write_bytes(b"extra")
        with self.assertRaisesRegex(RuntimeError, "extra"):
            build_record.check(self.root)


class Artifacts(unittest.TestCase):
    def setUp(self):
        work = TemporaryDirectory()
        self.addCleanup(work.cleanup)
        self.root = Path(work.name)
        self.expected = {"demo/clockwing": b"bin", "demo/guest.wasm": b"guest"}

    def compare(self, entries, *, executable=0o755, data=0o644):
        path = self.root / "kit.tar.gz"
        with tarfile.open(path, "w:gz") as archive:
            for name, blob in entries:
                item = tarfile.TarInfo(name)
                item.size = len(blob)
                item.mode = executable if name == "demo/clockwing" else data
                archive.addfile(item, BytesIO(blob))
        check_release.verify_tar(path, self.expected, "demo/clockwing")

    def compare_zip(self, entries, mode=0o100644):
        path = self.root / "kit.zip"
        with zipfile.ZipFile(path, "w") as archive:
            for name, blob in entries:
                item = zipfile.ZipInfo(name)
                item.create_system = 3
                item.external_attr = mode << 16
                with catch_warnings():
                    simplefilter("ignore", UserWarning)
                    archive.writestr(item, blob)
        check_release.verify_zip(path, self.expected)

    def test_exact(self):
        for run in (self.compare, self.compare_zip):
            run(list(self.expected.items())[::-1])

    def test_stale_missing_repeated_or_unlisted(self):
        items = list(self.expected.items())
        cases = [
            [items[0], ("demo/guest.wasm", b"GUEST")],
            items[:1],
            items + items[:1],
            items + [("other", b"x")],
            [items[0], ("demo/other", b"guest")],
        ]
        for run in (self.compare, self.compare_zip):
            for entries in cases:
                with self.subTest(format=run.__name__, entries=entries):
                    with self.assertRaises(ValueError):
                        run(entries)

    def test_permissions(self):
        for modes in ({"executable": 0o644}, {"data": 0o755}):
            with self.assertRaises(ValueError):
                self.compare(self.expected.items(), **modes)
        with self.assertRaises(ValueError):
            self.compare_zip(self.expected.items(), 0o120777)

    def test_contents(self):
        # A self-consistent manifest for different bytes must still fail.
        path = self.root / "demo.zip"
        original = {"x.cw": b"fn original"}
        substitute = {"x.cw": b"fn replaced"}
        def write(contents):
            with zipfile.ZipFile(path, "w") as archive:
                files = contents | {"CONTENTS.sha256": check_release.package.digest(contents)}
                for name, blob in files.items():
                    entry = zipfile.ZipInfo("demo/" + name)
                    entry.create_system = 3
                    entry.external_attr = 0o100644 << 16
                    archive.writestr(entry, blob)
        write(original)
        check_release.verify_kit(path, original, {})
        write(substitute)
        with self.assertRaises(ValueError):
            check_release.verify_kit(path, original, {})


if __name__ == "__main__":
    unittest.main(verbosity=2)
