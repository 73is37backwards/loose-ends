"""Enumerate every partial pairing on the six P rows and test both closures.

Run after building audit_referee.cpp. Counts are by number of retained pairs:
1, 30, 204, 232, 6, 0, 0 valid out of 140152 total.
"""
from itertools import combinations
from subprocess import run
from tempfile import TemporaryFile
from audit_worklist import evaluate

base = [0 if col in sig else -1
        for sig in combinations(range(4), 2) for col in range(4)]
free = tuple(i for i, v in enumerate(base) if v == -1)

def choices(slots, chosen):
    if not slots:
        yield chosen
        return
    i, *rest = slots
    yield from choices(rest, chosen)
    for k,j in enumerate(rest):
        yield from choices(rest[:k] + rest[k+1:], chosen + [(i,j)])

with TemporaryFile(mode="w+t", encoding="ascii") as f:
    te = [0]*7
    want = []
    for matching in choices(free, []):
        board = base[:]
        for k,(i,j) in enumerate(matching,1):
            board[i] = board[j] = k
        f.write("6 " + " ".join(map(str, board)) + "\n")
        result = evaluate([board[i:i+4] for i in range(0,24,4)])
        te[len(matching)] += result["valid"]
        want.append(f'{int(result["valid"])} {result["unresolved"]}')
    f.seek(0)
    out = run(["./audit_referee"], stdin=f, check=True, capture_output=True, text=True)
    assert out.stdout.splitlines() == want
assert len(want)==140152 and te==[1,30,204,232,6,0,0], (len(want),te)
print(f"{len(want)} partial pairings agreed exactly; admissible by size: {te}")
