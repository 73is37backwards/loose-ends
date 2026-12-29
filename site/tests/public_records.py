"""Contract checks shared by the preview and the isolated Pages payload."""
import json
import re
import sys
import unittest
from datetime import datetime
from html.parser import HTMLParser
from pathlib import Path
from tempfile import TemporaryDirectory
from urllib.request import urlopen
from xml.etree import ElementTree as ET

SITE = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SITE))
import data
import exports

FIELDS = set("slug url question answer title source_year posed_by field outcome status "
             "origin verification_scope authorship extended_by updated".split())


class Discovery(HTMLParser):
    def __init__(self, path):
        super().__init__()
        self.alternates = []
        self.evidence = []
        self.in_head = False
        self.feed(path.read_text())
        self.close()

    def handle_starttag(self, tag, attrs):
        d = dict(attrs)
        if tag == "head":
            self.in_head = True
        if self.in_head and tag == "link" and d.get("rel") == "alternate":
            self.alternates.append((d.get("type"), d.get("href")))
        if tag == "a" and d.get("id") == "axiom-evidence":
            self.evidence.append(d["href"])

    def handle_endtag(self, tag):
        if tag == "head":
            self.in_head = False


def check_bundle(root, source=SITE, *, published=False):
    """Walk actual records and resolve each link within this server's folder."""
    meta, _, _ = data.load()
    times, last = exports.chronology(source.parent)
    raw = root / "axioms.txt"
    assert raw.read_bytes() == (source / "axioms.txt").read_bytes(), "altered Lean axiom evidence"
    recorded = [line.partition(":")[0] for line in raw.read_text().splitlines() if line and not line.startswith("#")]
    requested = set(re.findall(r"^\s*#print axioms\s+(\S+)\s*$",
                               (source.parent / ".github/axioms.lean").read_text(), re.M))
    assert len(recorded) == len(set(recorded)) and set(recorded) == requested, "missing or spurious axiom reports"
    cat = json.loads((root / "catalogue.json").read_text())
    assert cat.keys() == {"schema_version", "problems"} and cat["schema_version"] == 1
    records = cat["problems"]
    assert [r["slug"] for r in records] == sorted(meta), "catalogue missing, duplicated or unordered records"
    for r in records:
        slug = r["slug"]
        d = meta[slug]
        assert set(r) == FIELDS and r["url"] == data.HOME + f"p/{slug}.html"
        assert (r["question"], r["source_year"], r["posed_by"], r["field"], r["outcome"], r["origin"],
                r["verification_scope"], r["authorship"], r["extended_by"]) == (
                    d["q"], d["year"], None if d["who"] == "-" else d["who"], d["field"], d["outcome"],
                    d["origin_key"], d["scope"], d["author"] or None, d.get("later"))
        assert all(isinstance(r[k], str) and r[k].strip() for k in ("title", "status", "answer"))
        assert all("$" not in r[k] for k in ("title", "answer")), f"{slug}: raw math in title/answer"
        assert r["updated"] == exports.stamp(times.get(slug)), f"{slug}: inaccurate update time"
        if r["updated"] is not None:
            datetime.fromisoformat(r["updated"])
        assert (root / f"p/{slug}.html").is_file()
    if last is None:
        assert not published and not (root / "feed.xml").exists()
    else:
        dated = [r for r in records if r["updated"] is not None]
        assert not published or len(dated) == len(records), "undated record published"
        check_feed(root, dated, exports.stamp(last))
    for page in [root / "index.html", root / "problems.html", *sorted((root / "p").glob("*.html"))]:
        links = Discovery(page)
        expected = [("application/json", "catalogue.json")]
        if last is not None:
            expected.append(("application/atom+xml", "feed.xml"))
        for kind, file in expected:
            assert [href for t, href in links.alternates if t == kind and
                    (page.parent / href).resolve() == (root / file).resolve()], f"{page}: {file} undiscoverable"
        if page.name.endswith("-proof.html"):
            assert links.evidence == ["../axioms.txt"], f"{page}: not linked to the published audit"
    return len(records), len(recorded)


def check_feed(root, records, last):
    ns = "{http://www.w3.org/2005/Atom}"
    feed = ET.parse(root / "feed.xml").getroot()
    assert feed.tag == ns + "feed" and feed.findtext(ns+"title") and feed.findtext(ns+"author/"+ns+"name")
    assert feed.findtext(ns+"id") == data.HOME+"feed.xml"
    assert feed.find(ns+"link[@rel='self']").get("href") == data.HOME+"feed.xml"
    assert feed.findtext(ns+"updated") == last
    entries = feed.findall(ns+"entry")
    assert len(entries) == len(records), "entry coverage differs from catalogue"
    for e, r in zip(entries, sorted(records, key=lambda x: x["updated"], reverse=True), strict=True):
        assert e.findtext(ns+"id") == e.find(ns+"link[@rel='alternate']").get("href") == r["url"]
        assert e.findtext(ns+"title") == r["question"]
        assert e.findtext(ns+"updated") == r["updated"] <= feed.findtext(ns+"updated")
        summary = e.findtext(ns+"summary")
        assert r["answer"] in summary and data.SCOPES[r["verification_scope"]] in summary


def check_served(url, root):
    for name in ("catalogue.json", "feed.xml", "axioms.txt"):
        if name == "feed.xml" and not (root / name).exists():
            continue
        with urlopen(url + name, timeout=10) as response:
            assert response.status == 200 and response.read() == (root / name).read_bytes(), name


class History(unittest.TestCase):
    def test_only_affected_records_change_date(self):
        import os
        import subprocess
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            self.assertEqual(exports.chronology(root), ({}, None))
            def git(*args, date=None):
                env = os.environ.copy()
                if date:
                    env.update(GIT_COMMITTER_DATE=date, GIT_AUTHOR_DATE=date)
                subprocess.run(["git", "-c", "user.name=Test", "-c", "user.email=t@example.org",
                                "-c", "commit.gpgsign=false", *args], cwd=root, env=env, check=True, capture_output=True)
            git("init", "-q")
            site = root / "site"
            site.mkdir()
            for s in ("first", "second"):
                f = root / "problems" / s / "README.md"
                f.parent.mkdir(parents=True)
                f.write_text(s)
            answers = site / "answers.txt"
            answers.write_text("first | Yes.\nsecond | No.\n")
            git("add", ".")
            git("commit", "-qm", "results", date="2020-01-02T03:04:05Z")
            a, _ = exports.chronology(root)
            answers.write_text("first | Sometimes.\nsecond | No.\n")
            git("add", ".")
            git("commit", "-qm", "precise scope", date="2021-01-02T03:04:05Z")
            b, latest = exports.chronology(root)
            self.assertEqual(a["second"], b["second"])
            self.assertEqual(b["first"], latest)
            self.assertEqual(exports.stamp(latest), "2021-01-02T03:04:05Z")
            self.assertEqual(exports.stamp(b["second"]), "2020-01-02T03:04:05Z")


if __name__ == "__main__":
    import serve
    n, m = check_bundle(SITE)
    check_served(serve.start(), SITE)
    print(f"{n} public catalogue records and Atom entries; {m} actual axiom reports")
    unittest.main()
