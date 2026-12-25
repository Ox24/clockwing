"""Compare every file in a release with a trusted checkout and local build.

Run after building the checkout and VSIX at the revision under review.
Nothing in the release directory is executed or unpacked. This checks identity
with the supplied inputs, not the correctness or origin of those inputs.
"""
import argparse
from hashlib import sha256
from pathlib import Path
import subprocess
import tarfile
import zipfile

if __package__:
    from . import package
else:
    import package


def require(ok, label):
    if not ok:
        raise ValueError(f"Release mismatch in {label}")


def verify_zip(path, expected):
    with zipfile.ZipFile(path) as archive:
        require(sorted(archive.namelist()) == sorted(expected), f"{path.name} file list")
        for entry in archive.infolist():
            name = entry.filename
            ref = expected[name]
            require(entry.create_system == 3 and entry.external_attr >> 16 == 0o100644,
                    f"{name} type or permissions")
            require(entry.file_size == len(ref) and archive.read(entry) == ref, name)


def verify_tar(path, expected, executable):
    unseen = set(expected)
    with tarfile.open(path, "r|gz") as archive:
        for entry in archive:
            name = entry.name
            require(name in unseen, f"{path.name} unexpected or repeated {name}")
            unseen.remove(name)
            ref = expected[name]
            require(entry.isfile() and entry.mode == (0o755 if name == executable else 0o644),
                    f"{name} type or permissions")
            require(entry.size == len(ref) and archive.extractfile(entry).read() == ref, name)
    require(not unseen, f"{path.name} missing {sorted(unseen)[:3]}")


def verify_editor(path, local, source):
    prefix = "editors/vscode/"
    entries = {"extension/" + name[len(prefix):].replace("README.md", "readme.md"): data
               for name, data in source.items() if name.startswith(prefix)}
    with zipfile.ZipFile(local) as reference:
        for key in ("extension.vsixmanifest", "[Content_Types].xml"):
            entries[key] = reference.read(key)
    verify_zip(path, entries)


def verify_kit(path, common, extra):
    files = common | extra
    files["CONTENTS.sha256"] = package.digest(files)
    root = path.name.removesuffix(".tar.gz").removesuffix(".zip")
    entries = {root + "/" + key: data for key, data in files.items()}
    if path.suffix == ".zip":
        verify_zip(path, entries)
    else:
        verify_tar(path, entries, root + "/clockwing")
    print(f"{path.name} · {len(files)} files match")


def verify_release(folder, windows, linux, editor):
    rev = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=package.ROOT, text=True).strip()
    common = package.contents(rev)
    kits = {
        package.NAME + "-offline.zip": {},
        package.NAME + "-windows-x86_64.zip": {"clockwing.exe": windows.read_bytes()},
        package.NAME + "-linux-x86_64.tar.gz": {"clockwing": linux.read_bytes()},
    }
    pdf = {name.split("/")[-1]: data for name, data in common.items()
           if name.startswith("output/pdf/") and name.endswith(".pdf")}
    extension = package.NAME + "-vscode.vsix"
    names = sorted([*kits, *pdf, extension])
    require(sorted(p.name for p in folder.iterdir()) == sorted([*names, "SHA256SUMS"]),
            "release file list")
    manifest = []
    for name in names:
        path = folder / name
        require(path.is_file() and not path.is_symlink(), name)
        manifest.append(f"{sha256(path.read_bytes()).hexdigest()}  {name}\n")
    sums = folder / "SHA256SUMS"
    require(not sums.is_symlink() and sums.read_bytes() == "".join(manifest).encode(), sums.name)
    for name, data in pdf.items():
        require((folder / name).read_bytes() == data == common["workbench/" + name], name)
    verify_editor(folder / extension, editor, common)
    for name, extra in kits.items():
        verify_kit(folder / name, common, extra)
    print(f"Clockwing {package.VERSION} · {rev}")
    print(f"{len(names)} downloads and SHA256SUMS match the checkout and supplied build inputs.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("folder", type=Path, help="directory with only the published files")
    parser.add_argument("--windows", type=Path, required=True, help="reference Windows executable")
    parser.add_argument("--linux", type=Path, required=True, help="reference Linux executable")
    parser.add_argument("--editor", type=Path, required=True, help="reference VSIX")
    args = parser.parse_args()
    try:
        verify_release(args.folder, args.windows, args.linux, args.editor)
    except (ValueError, KeyError, OSError, tarfile.TarError, zipfile.BadZipFile,
            subprocess.CalledProcessError) as error:
        parser.exit(1, f"{error}\n")


if __name__ == "__main__":
    main()
