"""Audit referee.cpp on all complete-edge deletions of the size-37 witness.

Also checks both alternate pairings of the endpoints of every pair of selected
edges, and a negative full-board control, against a separate closure program.
Run from this directory after compiling audit_referee.cpp (C++20).
"""
from itertools import combinations
from pathlib import Path
from subprocess import run
from tempfile import TemporaryFile
import json
from audit_worklist import evaluate

base = Path(__file__).resolve().parent.parent / "data"
a = sum(json.loads((base / "lower37.json").read_text()), [])
ids = sorted({i for i in a if i > 0})
bit = {v: 1 << i for i,v in enumerate(ids)}
assert len(ids) == 17
neg = sum(json.loads((base / "false38.json").read_text()), [])
def line(flat):
    return " ".join(map(str, [14, *flat])) + "\n"
def variants():
    for v,w in combinations(ids, 2):
        x,y = [i for i,h in enumerate(a) if h==v]
        z,t = [i for i,h in enumerate(a) if h==w]
        for j in (z,t):
            b = a[:]
            b[y],b[j] = b[j],b[y]
            yield b
    yield neg

mutations = list(variants())
with TemporaryFile(mode="w+t", encoding="ascii") as f:
    for m in range(1 << len(ids)):
        f.write(line([v if v <= 0 or not(m & bit[v]) else -1 for v in a]))
    for b in mutations:
        f.write(line(b))
    f.seek(0)
    out = run(["./audit_referee"], stdin=f, check=True, capture_output=True, text=True)
results = out.stdout.splitlines()
N = 1 << len(ids)
assert len(results)==N+len(mutations)
assert all(s=="1 0" for s in results[:N])
valid = 0
for b,s in zip(mutations,results[N:],strict=True):
    ref = evaluate([b[j:j+4] for j in range(0,56,4)])
    assert s == f'{int(ref["valid"])} {ref["unresolved"]}', (s,ref)
    valid+=ref['valid']
assert results[-1].startswith('0 ')
print(f'{N} complete-edge deletions accepted; {len(mutations)} rewired or full-board controls agreed, {len(mutations)-valid} rejected.')
