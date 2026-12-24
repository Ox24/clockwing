"""Check release-site references and the published documentation links offline."""
from html.parser import HTMLParser
from pathlib import Path
import re
import unittest
from urllib.parse import unquote, urljoin, urlsplit

ROOT = Path(__file__).resolve().parents[1]
SITE = "https://ox24.github.io/clockwing/"
REPO = "https://github.com/Ox24/clockwing/"


class Page(HTMLParser):
    def __init__(self, path):
        super().__init__()
        self.ids, self.links, self.duplicates = set(), [], []
        self.feed(path.read_text(encoding="utf-8"))
        self.close()

    def handle_starttag(self, tag, attrs):
        attrs = dict(attrs)
        ident = attrs.get("id")
        if ident:
            if ident in self.ids:
                self.duplicates.append(ident)
            self.ids.add(ident)
        for key in ("href", "src", "poster", "action"):
            if attrs.get(key):
                self.links.append((self.getpos()[0], attrs[key]))


def documents():
    for path in [ROOT/"README.md", *(ROOT/"docs").glob("*.md"),
                 *(ROOT/d/"README.md" for d in ("research", "validation", "paper"))]:
        for n, line in enumerate(path.read_text(encoding="utf-8").splitlines(),1):
            for url in re.findall(r"\]\((https://(?:ox24\.github\.io|github\.com)/[^ )]+)\)",line):
                yield path.relative_to(ROOT).as_posix(), n, url


def validate(folder):
    files = {f.relative_to(folder).as_posix(): f for f in folder.rglob("*") if f.is_file()}
    pages = {n:Page(p) for n,p in files.items() if n.endswith(".html")}
    failures = []
    def check(location, url):
        if url.startswith((REPO+"blob/main/", REPO+"tree/main/")):
            path = unquote(urlsplit(url.split("/main/",1)[1]).path)
            if path not in sources:
                failures.append(f"{location} missing repository path {path}")
            return
        if not url.startswith(SITE):
            return
        target = urlsplit(url[len(SITE):])
        name = unquote(target.path) or "index.html"
        anchor = unquote(target.fragment)
        if name not in files:
            failures.append(f"{location} missing site file {name}")
        elif anchor and name in pages and anchor not in pages[name].ids:
            failures.append(f"{location} no id {name}#{anchor}")
        elif name.endswith(".pdf") and anchor:
            if not re.fullmatch(r"page=[1-9]\d*",anchor):
                failures.append(f"{location} invalid PDF target {anchor}")
            else:
                data = files[name].read_bytes()
                if int(anchor[5:]) > len(re.findall(rb"/Type\s*/Page\b", data)):
                    failures.append(f"{location} page outside {name}#{anchor}")

    sources = set()
    for name in ["src","programs","projects","proofs","systems","events","research","hosts",
                 "tools","docs","paper","validation","brand","examples","networks","blocks",
                 "editors","profiles","devices","kernel","timed","output","traces","tests"]:
        sources.add(name)
        sources.update(p.relative_to(ROOT).as_posix() for p in (ROOT/name).rglob("*"))
    sources.update(p.name for p in ROOT.iterdir() if p.is_file())
    for name, page in pages.items():
        for ident in page.duplicates:
            failures.append(f"{name} duplicate id {ident}")
        for line, url in page.links:
            at = f"{name}:{line}"
            ref = urljoin(SITE+name, url)
            if not urlsplit(url).scheme and not ref.startswith(SITE):
                failures.append(f"{at} outside workbench {url}")
            check(at,ref)
    for file, line, url in documents():
        check(f"{file}:{line}",url)
    if "index.html" not in pages or set(pages) != {p.name for p in (ROOT/"site").glob("*.html")}:
        failures.append("release is missing a source page or contains an unexpected page")
    for filename in ["clockwing-language.pdf","language-citation.bib"]:
        original = ROOT/("paper" if filename.endswith(".bib") else "output/pdf")/filename
        if filename not in files or files[filename].read_bytes() != original.read_bytes():
            failures.append(f"{filename} is stale or missing")
    print(folder.name,len(pages),"pages,",sum(len(p.links) for p in pages.values()),"references")
    return failures


class Links(unittest.TestCase):
    def test_release(self):
        for name in ("public", "offline"):
            with self.subTest(build=name):
                self.assertEqual(validate(ROOT/"dist"/name), [])


if __name__ == "__main__":
    unittest.main(verbosity=2)
