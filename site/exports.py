"""Public catalogue records and Atom entries. Neither export invents authorship or dates."""
import json
import re
import subprocess
from datetime import datetime, timezone
from xml.etree import ElementTree as ET

import data

ATOM = "http://www.w3.org/2005/Atom"


def chronology(root):
    """Last committed changes to problem READMEs, Lean code and catalogue rows.

    An archive without Git history has unknown timestamps, not today's date.
    """
    if not (root / ".git").exists():
        return {}, None

    def git(*args):
        return subprocess.check_output(["git", *args], cwd=root, text=True, encoding="utf-8")

    if git("rev-parse", "--is-shallow-repository").strip() != "false":
        return {}, None
    records, latest = {}, None

    def scan(lines, groups):
        nonlocal latest
        timestamp = None
        for line in lines.splitlines():
            if line.startswith(":") and line[1:].isdigit():
                timestamp = int(line[1:])
                latest = max(latest or timestamp, timestamp)
            elif timestamp is not None:
                for slug in groups(line):
                    records[slug] = max(timestamp, records.get(slug, timestamp))

    def folder(line):
        match = re.match(r"^problems/([a-z0-9_]+)/", line)
        return [match[1]] if match else []

    # A merged change reaches this version at the merge commit.
    base = ["log", "--first-parent", "--diff-merges=first-parent", "--no-renames", "--format=:%ct"]
    scan(git(*base, "--name-only", "--", ":(glob)problems/*/README.md",
             ":(glob)problems/*/lean/**/*.lean"), folder)

    def table(line):
        if line.startswith(("+|", "-|")):
            return re.findall(r"\]\(problems/([a-z0-9_]+)/?\)", line)
        match = re.match(r"[+-]([a-z0-9_]+) \| ", line)
        return [match[1]] if match else []

    scan(git(*base, "--no-color", "--no-ext-diff", "--unified=0", "-p", "--",
             "site/answers.txt", "site/problems.txt", "site/results.txt"), table)
    return records, latest


def stamp(timestamp):
    return datetime.fromtimestamp(timestamp, timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ") if timestamp is not None else None


def exports(meta, plain, times, last, home=data.HOME):
    """Serialize by slug (catalogue) and descending source date, then slug (feed)."""
    records = []
    for slug, d in sorted(meta.items()):
        base = f"problems/{slug}"
        records.append({
            "slug": slug, "url": f"{home}p/{slug}.html",
            "question": d["q"], "answer": plain(d["short"], "."),
            "title": plain(d["title"], base), "source_year": d["year"],
            "posed_by": None if d["who"] == "-" else d["who"], "field": d["field"],
            "outcome": d["outcome"], "status": plain(d["status"], base),
            "origin": d["origin_key"], "verification_scope": d["scope"],
            "authorship": d["author"] or None,
            "extended_by": d.get("later"),
            "updated": stamp(times.get(slug)),
        })
    payload = {"schema_version": 1, "problems": records}
    files = {"catalogue.json": json.dumps(payload, ensure_ascii=False, indent=2) + "\n"}
    if last is None:
        return files
    # Feed author publishes the index and is not identified as a result author.
    feed = ET.Element("feed", xmlns=ATOM)
    put = ET.SubElement
    put(feed, "id").text = home + "feed.xml"
    put(feed, "title").text = "Loose Ends: catalogue updates"
    put(feed, "updated").text = stamp(last)
    put(feed, "link", href=home + "feed.xml", rel="self", type="application/atom+xml")
    put(feed, "link", href=home + "problems.html", rel="alternate")
    put(put(feed, "author"), "name").text = "Loose Ends catalogue"
    for r in sorted((r for r in records if r["updated"]), key=lambda r: (-times[r["slug"]], r["slug"])):
        entry = put(feed, "entry")
        put(entry, "id").text = r["url"]
        put(entry, "title").text = r["question"]
        put(entry, "updated").text = r["updated"]
        put(entry, "link", href=r["url"], rel="alternate", type="text/html")
        put(entry, "summary").text = " ".join((r["answer"], r["status"].rstrip(".") + ".",
                                              data.ORIGINS[r["origin"]] + ".", data.SCOPES[r["verification_scope"]] + "."))
    ET.indent(feed)
    files["feed.xml"] = '<?xml version="1.0" encoding="utf-8"?>\n' + ET.tostring(feed, encoding="unicode") + "\n"
    return files
