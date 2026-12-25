#!/usr/bin/env python3
"""Bring new problems into the site.

Usage: python3 site/add.py            (needs Chrome and Pillow only if an object was added or changed)

For every folder of problems/ that the site does not know, this writes a line in problems.txt and in answers.txt, taken from the
README of the problem and from RESULTS.md. Then it draws what is missing, builds the pages and checks them. The lines are drafts:
the page is complete and correct with them, but the question and the answer still have to be put in plain words.
"""
import math, re, subprocess, sys, time, urllib.request
from collections import Counter
from pathlib import Path

HERE = Path(__file__).resolve().parent; ROOT = HERE.parent; DRAFT = "# draft, to be written in plain words:"
rows = lambda f: [l.split(" | ") for l in (HERE / f).read_text().splitlines() if l and l[0] != "#"]
plain = lambda t: re.sub(r"\s+", " ", re.sub(r"[*`\\]", "", re.sub(r"\[([^\]]*)\]\([^)]*\)", r"\1", t))).strip()
known = {r[0].strip(): r[1].strip() for r in rows("problems.txt")}; readme = lambda s: (ROOT / "problems" / s / "README.md").read_text()
new = sorted({p.parent.name for p in ROOT.glob("problems/*/README.md")} - set(known))

def words(t): return set(re.findall(r"[a-z]{4,}", re.sub(r"\$[^$]*\$|\(https?[^)]*\)", " ", t.lower())))
def field(s):
    """the field whose problems use the same words. Right for about 7 in 10 of the problems that were here first"""
    W = {x: words(readme(x)) for x in known}; N = len(W); every = Counter(w for x in W for w in W[x]); size = Counter(known.values())
    seen = {f: Counter(w for x in W if known[x] == f for w in W[x]) for f in size}
    return max(size, key=lambda f: sum(math.log((seen[f][w] + every[w] / N) / (size[f] + 1) / (every[w] / N)) for w in words(readme(s)) if every[w] > 1))
def draft(s):
    t = readme(s); src = re.search(r"^\**Source:\**\s*(.*)", t, re.M); row = next((l for l in (ROOT / "RESULTS.md").read_text().splitlines() if re.match(rf"\| \[.*?\]\(problems/{s}/?\)", l)), None)
    if not src: raise SystemExit(f"problems/{s}/README.md has no Source line")
    if not row: raise SystemExit(f"RESULTS.md has no line for {s}")
    src = src[1]; year = re.search(r"\b(?:1[89]|20)\d\d\b", re.sub(r"\(https?[^)]*\)", "", src)); arxiv = re.search(r"arxiv\.org/\w+/(\d\d)\d\d\.", src)
    who = re.sub(r"\s*\(?\b(1[89]|20)\d\d.*", "", plain(re.match(r"\[?([^,\]]+)", src)[1])).replace("–", ", "); cell = re.split(r"(?<!\\)\|", re.sub(r"\$[^$]*\$", lambda m: m[0].replace("|", "\x01"), row))[2].replace("\x01", "|").strip()
    return [s, field(s), year[0] if year else "20" + arxiv[1] if arxiv else "-", who, plain(re.match(r"# (.*)", t)[1])], [s, cell]
def server():
    try: urllib.request.urlopen("http://localhost:8765/site/", timeout=2); return None
    except OSError: p = subprocess.Popen([sys.executable, "-m", "http.server", "8765", "--bind", "127.0.0.1"], cwd=ROOT, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL); time.sleep(1); return p

for s in new:
    for f, r in zip(("problems.txt", "answers.txt"), draft(s)):
        t = (HERE / f).read_text(); (HERE / f).write_text(t.rstrip("\n") + f"\n{DRAFT}\n" + " | ".join(r) + "\n")
    print("new:", s)
slugs = re.findall(r"^  def\('(\w+)'", (HERE / "assets/objects.js").read_text(), re.M); placed = {r[0] for r in rows("heroes.txt")}
undrawn = [s for s in slugs if s not in placed or not all((HERE / f"assets/o/{s}-{t}.avif").exists() for t in ("light", "dark", "light-big", "dark-big"))]
if undrawn:
    p = server()
    try: subprocess.run(["node", str(HERE / "draw.mjs"), *undrawn], check=True)
    finally: p and p.terminate()
subprocess.run([sys.executable, str(HERE / "build.py")], check=True); sys.exit(subprocess.run([sys.executable, str(HERE / "tests/check.py")]).returncode)
