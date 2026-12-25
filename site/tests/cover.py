"""python3 site/tests/cover.py folder : which code of assets/ no test has run. The suites write to the folder when COVER names it (test.py does it).
Code that no test can reach carries a comment `untested: why` on its line, or on the line before. The alarms of objects.js, which say that a drawing is
not what its caption says, must never run."""
import json, re, sys
from pathlib import Path
SITE = Path(__file__).resolve().parent.parent; ran = {}
for f in Path(sys.argv[1]).glob("*.json"):
    d = json.loads(f.read_text())      # a list from Chrome, or what Node writes when NODE_V8_COVERAGE names the folder
    for s in d["result"] if isinstance(d, dict) else d:
        n = re.search(r"/assets/([\w-]+\.js)", s["url"]); n = n and n[1]
        if not n: continue
        t = (SITE / "assets" / n).read_text(); on = bytearray(len(t.encode("utf-16-le")) // 2)
        for r in sorted((r for x in s["functions"] for r in x["ranges"]), key=lambda r: (r["startOffset"], -r["endOffset"])): on[r["startOffset"]:r["endOffset"]] = bytes([1 if r["count"] else 0]) * (min(r["endOffset"], len(on)) - r["startOffset"])
        a = ran.setdefault(n, bytearray(len(on))); ran[n] = bytearray(x | y for x, y in zip(a, on)) if any(on) else a
names = {f.name for f in (SITE / "assets").glob("*.js")}; bad = 0; total = done = 0
for n in sorted(names):
    t = (SITE / "assets" / n).read_text(); u = t.encode("utf-16-le"); on = ran.get(n)
    if on is None: print(f"  PROBLEM {n}: no test loads it"); bad += 1; continue
    total += len(on); done += sum(on); i = 0
    while i < len(on):
        if on[i]: i += 1; continue
        j = i
        while j < len(on) and not on[j]: j += 1
        piece = u[2 * i:2 * j].decode("utf-16-le", "replace").strip(); line = u[:2 * i].decode("utf-16-le", "replace").count("\n") + 1; L = t.splitlines(); near = " ".join(L[max(0, line - 2):line])
        if re.search(r"\w", piece) and not re.fullmatch(r"\W*(else|return)?\W*", piece) and "untested:" not in near and not (n == "objects.js" and re.match(r"throw\b", piece)): bad += 1; print(f"  PROBLEM {n}:{line}: never run: {' '.join(piece.split())[:150]}")
        i = j
print(f"{100 * done / max(1, total):.1f}% of the code of the pages has run" + (f", {bad} pieces have not" if bad else "")); sys.exit(bool(bad))
