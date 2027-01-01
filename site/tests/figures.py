"""python3 site/tests/figures.py : the figure of a proof, for every problem that has one, also where an object takes its place today. rule: proof-figure
Every theorem is there once, every thread is one that Lean finds in the proof, no thread crosses another, and nothing comes near the edge.
No dot lies on another either; only the smallest ones may touch what is beside them, where hundreds share a ring."""
import math, sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
import json, re
import data, figure, trees

INK = figure.colours((data.HERE / "src/site.css").read_text()); bad = []; seen = 0


def check(name, T):
    say = lambda m: bad.append(f"{name}: {m}"); A = T["all"]; kids, line, at = figure.places(T); top = line[0]
    pieces = sorted(i for i in line if i >= 0); held = [c for i in line for c in kids[i]]
    if pieces != [i for i, d in enumerate(A) if d["k"] == "theorem"]: say("a theorem is missing, or is there twice")
    if sorted(held) != sorted(i for i in line if i != top): say("a piece that hangs from nothing, or from two")
    for i in line:
        for c in kids[i]:
            if c not in (A[i]["u"] if i >= 0 else T["heads"]): say(f"a thread that is not in the proof: {i}, {c}")
    # A thread stays between its ring and the next, and the order around the circle is the same on both: then no two of them cross.
    ring = figure.hang(T)[1]
    for k in range(1, max(ring.values())):
        L = sorted((at[c][1], at[i][1]) for i in line for c in kids[i] if ring[c] == k + 1)
        if any(a[1] > b[1] for a, b in zip(L, L[1:])): say(f"threads cross after ring {k}")
    P = sorted((r * math.cos(a), r * math.sin(a), s) for r, a, s in at.values())
    for n, (x, y, s) in enumerate(P):
        if math.hypot(x, y) + s > figure.H / 2 - 16: say("it comes near the edge"); break
        for X, Y, S in P[n + 1:]:
            if X - x > 2 * figure.CENTRE: break
            if min(s, S) > figure.SIZES[0] and math.hypot(X - x, Y - y) < s + S - .01: say(f"two dots touch: {(x, y, s)}, {(X, Y, S)}"); break
    # gold serves several, blue rests on others, and ink hangs straight from Mathlib
    uses = [sum(i in set(d["u"]) for d in A) for i in range(len(A))]; want = {"ink": 0, "sun": 0, "blue": 0}
    for i in pieces:
        if i != top: want["ink" if not A[i]["u"] else "sun" if uses[i] > 1 else "blue"] += 1
    if ("Gold" in figure.caption(T)) != any(n > 1 for n in uses): say("the caption speaks of gold dots, and there are none, or the other way round")
    for outcome in data.OUTCOMES.values():
        for ink in INK:
            svg = figure.draw(T, outcome, ink)
            got = {k: sum(len(re.findall("h0", d)) for c, d in re.findall(r'<path stroke="(#\w+)" stroke-width="[^"]+" d="([^"]*)"', svg) if c == ink[k]) for k in want}
            if got != want: say(f"its dots have the colours {got}, and the proof says {want}")
            if svg.count("h0") != len(line) - 1 or len(re.findall(r"C-?\d", svg)) != len(line) - 1: say("the drawing lacks a dot or a thread")


for s, T in sorted(trees.all_kept(sorted(p.parent.name for p in data.ROOT.glob("problems/*/README.md"))).items()):
    if T: seen += 1; check(s, json.loads(T["text"]))
# the smallest ones: a result alone, one with a single step, and two results that share it
piece = lambda *u: {"k": "theorem", "u": list(u)}
for name, heads, A, words in (("one", [0], [piece()], "a single theorem"), ("two", [0], [piece(1), piece()], "one theorem, which it uses"), ("shared", [0, 1], [piece(2), piece(2), piece()], "3 theorems, each tied to one that uses it. Gold")):
    T = {"heads": heads, "all": A}; check(name, T)
    if words not in figure.caption(T): bad.append(f"{name}: its caption says {figure.caption(T)!r}")
# the sizes, on a proof that grows by one piece from each to the next, and on fans of more and more pieces
fan = lambda n: {"heads": [0], "all": [piece(*range(1, n + 1)), *(piece() for _ in range(n))]}
chain = {"heads": [0], "all": [*(piece(i + 1) for i in range(12)), piece()]}
fork = {"heads": [0], "all": [piece(1), piece(2, 3), piece(), *(piece(i + 1) for i in range(3, 20)), piece()]}      # a short thread beside a long one
for name, T, want in (("a chain", chain, [20, 7.5, 5.5, 4, 3, 2.2]), ("a fork", fork, [20, 7.5, 4, 3, 2.2, 1.6]), *((f"a fan of {n}", fan(n), [20, size]) for n, size in ((12, 13), (40, 13), (70, 7.5), (90, 5.5), (120, 4), (150, 3), (200, 2.2)))):
    check(name, T); got = sorted({s for _, _, s in figure.places(T)[2].values()}, reverse=True)
    if got != want: bad.append(f"{name}: dots of {got}, and they were {want}")
print(*("PROBLEM " + b for b in bad[:30]), sep="\n"); print(f"{seen} figures of proofs" if not bad else f"{len(bad)} problems found"); sys.exit(bool(bad))
