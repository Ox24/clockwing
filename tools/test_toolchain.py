"""Portable builds must reject paths in a CLI and in either browser form."""
from base64 import b64encode
import json
from pathlib import PureWindowsPath
import unittest

from toolchain import environment, portable, embedded, SEP


def offline(module):
    return b"window.clockwingOffline="+json.dumps({
        "wasm": b64encode(module).decode(), "examples": [],
    }).encode()+b";\n"


class Packaging(unittest.TestCase):
    root = PureWindowsPath("C:/Workspace With Spaces/clockwing")
    clean = b"\0asm\x01\0\0\0kernel/src/domain.rs"

    def test_dependency_flags(self):
        for env in [{"RUSTFLAGS": "-C opt-level=s"},
                    {"RUSTFLAGS": "ignored", "CARGO_ENCODED_RUSTFLAGS": "-C"+SEP+"opt-level=s"}]:
            flags = environment(self.root, env)["CARGO_ENCODED_RUSTFLAGS"].split(SEP)
            self.assertEqual(flags, ["-C", "opt-level=s", "--remap-path-prefix="+str(self.root)+"=.",
                                     "--remap-path-prefix="+self.root.as_posix()+"=."])

    def test_path_in_panic_location(self):
        for path in (self.root.as_posix(), str(self.root).lower()):
            for coding in ("utf-8", "utf-16-le"):
                bad = b"A"+path.encode(coding)+b"B"
                with self.assertRaises(RuntimeError):
                    portable(bad, "cli", self.root)
                with self.assertRaises(RuntimeError):
                    embedded(bad, offline(bad), self.root)

    def test_stale_copy(self):
        script = offline(self.clean)
        embedded(self.clean, script, self.root)
        for old in (offline(self.clean+b"x"), script+script, b""):
            with self.assertRaises(RuntimeError):
                embedded(self.clean, old, self.root)


if __name__ == "__main__":
    unittest.main()
