#!/usr/bin/env python3
"""Puts in a folder what the public site needs, and nothing else.

Usage: python3 site/publish.py folder      (the folder must be new or empty)

It builds the pages, copies them with the parts of assets/ that they ask for, makes the picture of every link (share.mjs, with Chrome) and
then reads the folder as a visitor would: every address inside it must exist. .github/workflows/publish.yml sends the result to GitHub Pages.
"""
import json, os, re, shutil, subprocess, sys
from pathlib import Path
import data, serve, pipeline
from data import HERE, HOME

def files():
    """the pages that build.py has just written, and every part that they, the style sheet and the 3D code name"""
    pages = [HERE / "sitemap.xml", *sorted(HERE.glob("*.html")), *sorted((HERE / "p").glob("*.html"))]; parts = {"texts.json", "font/OFL.txt"}
    for f in pages: parts |= {m for m in re.findall(r'assets/([\w./-]+\.\w+)', f.read_text())}
    parts |= {f"t/{f.name}" for f in (HERE / "assets/t").glob("*.txt")}      # the files of code, which a page asks for one by one
    parts |= {m for m in re.findall(r'url\(["\']?([^)"\']+)', (HERE / "assets/site.css").read_text()) if not m.startswith(("data:", "#"))}
    return [HERE / "axioms.txt", HERE / "catalogue.json", HERE / "feed.xml", *pages, *(HERE / "assets" / p for p in sorted(parts))]

def broken(out):
    """addresses of this site that lead to nothing in the folder"""
    L = []
    for f in [*out.glob("*.html"), *(out / "p").glob("*.html")]:
        t = f.read_text(); root = re.sub(r"https?://[^/]+", "", HOME)
        for m in {x for y in re.findall(r'(?:href|src|content|data-code|data-texts|data-tree)="([^"]*)"', t) for x in y.split()}:
            if m.startswith(HOME): to = out / m[len(HOME):]
            elif m.startswith(root): to = out / m[len(root):]
            elif re.match(r"[\w./-]+\.(html|js|css|avif|json|svg|png|woff2|txt|xml)\b", m) and "/" + m not in t.replace('"' + m, ""): to = f.parent / m
            else: continue
            to = Path(re.sub(r"[?#].*", "", str(to)))
            if not (to / "index.html" if to.is_dir() else to).is_file(): L.append(f"{f.relative_to(out)}: {m}")
    for x in re.findall(r"<loc>([^<]*)</loc>", (out / "sitemap.xml").read_text()):
        if not (out / (x[len(HOME):] or "index.html")).is_file(): L.append(f"sitemap.xml: {x}")
    return sorted(set(L))

def main(out):
    out = Path(out).resolve()
    if out.exists() and any(out.iterdir()): raise SystemExit(f"{out} is not empty")
    if pending := pipeline.pending_errors(): raise SystemExit("\n".join(pending))
    subprocess.run([sys.executable, str(HERE / "build.py")], check=True)
    if not (HERE / "feed.xml").is_file() or any(
        not r["updated"] for r in json.loads((HERE / "catalogue.json").read_text())["problems"]
    ):
        raise SystemExit("Cannot publish undated entries; commit every result and use a full Git checkout.")
    pages = [*HERE.glob("*.html"), *(HERE / "p").glob("*.html")]
    if errors := pipeline.archive_errors(pipeline.page_links(pages), data.ROOT):
        raise SystemExit("\n".join(errors))
    for f in files(): to = out / f.relative_to(HERE); to.parent.mkdir(parents=True, exist_ok=True); shutil.copy2(f, to)
    subprocess.run(["node", str(HERE / "share.mjs"), str(out / "share")], check=True, env={**os.environ, "SITE_URL": serve.start()})
    if L := broken(out): print(*("PROBLEM " + x for x in L[:20]), sep="\n"); raise SystemExit(f"{len(L)} addresses lead to nothing")
    F = [f for f in out.rglob("*") if f.is_file()]; print(f"{len(F)} files, {sum(f.stat().st_size for f in F) / 2**20:.1f} MB, ready in {out}")

if __name__ == "__main__":
    if len(sys.argv) != 2: raise SystemExit(__doc__)
    main(sys.argv[1])
