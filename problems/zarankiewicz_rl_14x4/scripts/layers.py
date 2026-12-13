"""Simultaneous recurrence in the paper. No other module of this package is used."""
from pathlib import Path
from itertools import combinations
import json

def count(M):
    values = sum(M, [])
    occ = [i for i, t in enumerate(values) if t != -1]
    labels = sorted(set(values) - {-1, 0})
    pairs = {a: tuple(i for i, x in enumerate(values) if x == a) for a in labels}
    assert all(len(e) == 2 for e in pairs.values())
    def rect(i, j):
        if i // 4 == j // 4 or i % 4 == j % 4:
            return None
        return tuple(sorted([i, j, i // 4 * 4 + j % 4, j // 4 * 4 + i % 4]))
    def linked(i, j):
        return values[i] > 0 and values[i] == values[j]
    K = {None}
    for i, j in combinations(range(len(values)), 2):
        R = rect(i, j)
        if R is None:
            continue
        a, b, c, d = R
        if any(values[x] < 0 for x in R) or (linked(a, d) and linked(b, c)):
            K.add(R)
    seen = set()
    sizes = []
    increments = []
    while True:
        active = {a for a, e in pairs.items() if rect(*e) in K}
        sizes.append(len(K) - 1)
        increments.append(sorted(active - seen))
        seen = active
        new = set(K)
        for t in active:
            i, j = pairs[t]
            for z in occ:
                if z == i or z == j:
                    continue
                if rect(i, z) in K:
                    new.add(rect(j, z))
                if rect(j, z) in K:
                    new.add(rect(i, z))
        if new == K:
            return sizes, increments
        K = new

if __name__ == '__main__':
    base = Path(__file__).resolve().parent
    if (base.parent / 'data').is_dir():
        base = base.parent / 'data'
    M = json.loads((base / 'lower37.json').read_text())
    sizes, increments = count(M)
    print('Stage, grounded rectangles, newly identified labels:')
    for i, (n, labels) in enumerate(zip(sizes, increments)):
        print(i, n, *labels)
    assert sizes == [78, 180, 232, 304, 373, 397, 453, 494, 515, 527, 535, 539, 543, 544, 545, 546]
    assert sum(map(len, increments)) == 17
    N = json.loads((base / 'false38.json').read_text())
    sizes, increments = count(N)
    print('Negative control: identified, unresolved:', sum(map(len, increments)), 546-sizes[-1])
    assert sum(map(len, increments)) == 18 and 546-sizes[-1] == 16
