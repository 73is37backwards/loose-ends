#!/usr/bin/env python3
"""Bring new problems into the site.

Usage: python3 site/add.py            (needs Chrome and Pillow only if an object was added or changed)

For every folder of problems/ that the site does not know, and that held.txt does not keep off it, this writes a line in problems.txt and in answers.txt, taken from the
README of the problem and from results.txt. Then it draws the pictures that are missing or older than their code, builds the pages
and checks them. The lines are drafts: the page is complete and correct with them, but the question and the answer still have to be
put in plain words. It can be stopped and run again at any moment.
"""
import math, os, re, subprocess, sys
from collections import Counter
import data, serve
from data import DRAFT, HERE, LIMIT, ROOT
from tex import mathml

errors = []; P, A = (data.table(f, errors) for f in ("problems.txt", "answers.txt")); folders = {p.parent.name for p in ROOT.glob("problems/*/README.md")}
own, later = data.results(errors); off = data.held(errors); new = sorted(folders - (set(P) & set(A)) - set(off)); text = lambda s: (ROOT / "problems" / s / "README.md").read_text()
for s in sorted((set(P) | set(A)) - folders): errors.append(f"problems.txt or answers.txt: there is no problems/{s}. If the folder has a new name, change it there; if it is gone, delete its lines")
for s in new:
    if s not in own and s not in later: errors.append(f"results.txt: no line for {s}")
R = {s: data.readme(s, errors) for s in new}
if errors: print(*errors, sep="\n"); raise SystemExit(f"{len(errors)} mistake{'s' * (len(errors) != 1)}: nothing was written")

def math_words(m): h = mathml(m[1]); return "…" if re.search(r"<m(sup|sub|subsup|frac|sqrt|root|under|over|underover|table)\b", h) else re.sub(r"<[^>]+>|[\u2061-\u2064\u200b]", "", h)
def plain(t): t = re.sub(r"\$([^$]+)\$", math_words, re.sub(r"\[([^\]]*)\]\([^)]*\)", r"\1", t)); return re.sub(r"\s+", " ", re.sub(r"[*`\\$]", "", t).replace("|", "∣")).strip()
def short(t, n): return t if len(t) <= n else t[:n - 1].rsplit(" ", 1)[0].rstrip(",;:") + "…"
def words(t): return set(re.findall(r"[a-z]{4,}", re.sub(r"\$[^$]*\$|\(https?[^)]*\)", " ", t.lower())))
def field(s):
    """the field whose problems use the same words. Right for about 7 in 10 of the problems that were here first"""
    known = {x: r[0] for x, r in P.items()}; W = {x: words(text(x)) for x in known}; N = len(W); every = Counter(w for x in W for w in W[x]); size = Counter(known.values())
    seen = {f: Counter(w for x in W if known[x] == f for w in W[x]) for f in size}
    return max(sorted(size), key=lambda f: sum(math.log((seen[f][w] + every[w] / N) / (size[f] + 1) / (every[w] / N)) for w in sorted(words(text(s))) if every[w] > 1))
def year(s):
    src = R[s]["source"]; y = re.search(r"\b(?:1[89]|20)\d\d\b", re.sub(r"https?://\S+", "", src)); arxiv = re.search(r"arxiv\.org/\w+/(\d\d)\d\d\.", src)
    return y[0] if y else "20" + arxiv[1] if arxiv else "-"
def answer(s):
    t = own[s]["result"] if s in own else f"This is an earlier step of {plain(R[later[s][0]]['title'] if later[s][0] in R else data.readme(later[s][0], [])['title'])}."
    return re.sub(r"\s+", " ", re.sub(r"\$[^$]*\$", lambda m: m[0].replace(" | ", r" \mid "), t).replace(" | ", " ∣ "))
def insert(name, s, line):
    """in alphabetical order, so that two people who add different problems seldom touch the same place"""
    L = (HERE / name).read_text().splitlines(); at = next((i for i, l in enumerate(L) if l.split(" | ")[0] > s), len(L))
    while at and L[at - 1] == DRAFT: at -= 1
    data.write(HERE / name, "\n".join([*L[:at], DRAFT, line, *L[at:]]) + "\n")

for s in new:      # who asked is left open: the first name of the Source line is often not the author of the question
    if s not in P: insert("problems.txt", s, " | ".join([s, field(s), year(s), "-", short(plain(R[s]["title"]), LIMIT["question"])]))
    if s not in A: insert("answers.txt", s, f"{s} | {answer(s)}")
    print("new:", s)
old = data.table("heroes.txt", []); draw = [s for s, _, stamp in data.objects() if s not in old or old[s][2] != stamp or not all((data.ASSETS / f"o/{s}-{t}.avif").exists() for t in data.PICTURES)]
if draw: print("drawing", len(draw), "objects"); subprocess.run(["node", str(HERE / "draw.mjs"), *draw], check=True, env={**os.environ, "SITE_URL": serve.start()})
sys.exit(subprocess.run([sys.executable, str(HERE / "test.py"), "quick"]).returncode)
