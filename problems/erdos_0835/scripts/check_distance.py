"""Check the trade inequalities without floating point, using Python 3.

Includes all 29 other labeled S(3,4,8) against one fixed system, and
six differences of S(5,6,12). Check every projection, all matchings at
k <= 4 and all local matchings at k = 6. Wrong singleton and row-degree
claims must fail. Expected finite bounds per side 66368 and 360504.
"""
from collections import Counter, defaultdict
from itertools import combinations, permutations, product
from math import comb
from random import Random


def matchings(xs):
    if not xs:
        yield ()
        return
    a, *rest = xs
    for i, b in enumerate(rest):
        for m in matchings(rest[:i]+rest[i+1:]):
            yield (a | b,) + m


def design(k):
    if k == 2:
        return {3, 12}
    if k == 4:
        return {sum(1 << x for x in (a, b, c, d))
                for a, b, c, d in combinations(range(8), 4) if not a ^ b ^ c ^ d}
    blocks = set()
    for u in product(range(3), repeat=6):
        w = [0]*11
        for i, t in enumerate(u):
            for j, a in enumerate((-1, 0, 1, -1, 1, 1)):
                w[i+j] += t*a
        w.append(-sum(w))
        b = sum(1 << j for j, a in enumerate(w) if a % 3)
        if b.bit_count() == 6:
            blocks.add(b)
    return blocks


def defect(b, pairs):
    return sum(not b & p for p in pairs)


def check(k, s, t):
    h = s ^ t
    m = len(h)
    sign = {b: 1 if b in s else -1 for b in h}
    local = {b: tuple(sorted(b ^ c for c in h if (b ^ c).bit_count() == 2)) for b in h}
    for b, moves in local.items():
        assert len(moves) == k and sum(moves) == (1 << (2*k))-1
        assert all(sign[b ^ p] == -sign[b] for p in moves)
    bad = set()
    for a in h:
        rows = defaultdict(list)
        for b in h:
            rows[a & b].append(b)
        assert len(rows) == 1 << k
        singles = 0
        for x, row in rows.items():
            w = sign[a]*(-1)**(k-x.bit_count())
            assert sum(sign[b] for b in row) == w
            for p in local[a]:
                assert sum(sign[b] for b in row if b & p & ~a) == w*int(not (p & x))
            if len(row) == 1:
                assert not defect(row[0], local[a])
                singles += 1
            ds = [defect(a, local[b]) for b in row]
            assert 2**sum(ds) <= len(row)**len(row)
            assert sum(2**(k-d) for d in ds) >= 2**k
            if sum(3**(k-d) for d in ds) < 3**k:
                bad.add('base three')
        assert m + 2*singles >= 3*2**k
        # A proposed bound with five instead of three must fail somewhere.
        if m + 4*singles < 5*2**k:
            bad.add('five')
    ms = set(local.values())
    if k <= 4:
        ms = {tuple(sorted(q)) for q in matchings([1 << i for i in range(2*k)])}
    profile = {q: {b: defect(b, q) for b in h} for q in ms}
    if k == 4 and m == 24:
        assert max(sum(j == 0 for j in v.values()) for v in profile.values()) == 12
    assert sum(sum(2**(k-j) for j in profile[q].values())
               for q in local.values()) >= m*4**k
    for q, layer in profile.items():
        groups = defaultdict(list)
        for b, j in layer.items():
            groups[tuple((p, p & b) for p in q if not p & b or p & b == p)].append(b)
            changes = Counter(layer[b ^ p]-j for p in local[b])
            u, d = changes[1], changes[-1]
            inside = sum(p in q for p in local[b])
            assert set(changes) <= {-1, 0, 1}
            assert d <= 2*j and k-inside <= 4*j+u-d
        for blocks in groups.values():
            edges = sum(sum(p in q for p in local[b]) for b in blocks)
            assert 2**edges <= len(blocks)**len(blocks)
            # Repair the pairs with two or zero selected endpoints.
            b = blocks[0]
            full = [p for p in q if p & b == p]
            empty = [p for p in q if not p & b]
            new = [p for p in q if p not in full+empty]
            for p, r in zip(full, empty):
                z = (p & -p) | (r & -r)
                new.extend((z, p ^ r ^ z))
            assert all(not defect(c, new) for c in blocks)
    return bad


def run(k):
    s = design(k)
    cover = Counter(b ^ (1 << j) for b in s for j in range(2*k) if b >> j & 1)
    assert len(cover) == comb(2*k, k-1) and set(cover.values()) == {1}
    rng = Random(835)
    orders = permutations(range(2*k)) if k < 6 else (rng.sample(range(12), 12) for _ in range(6))
    copies = {frozenset(sum(1 << p[j] for j in range(2*k) if b >> j & 1)
                        for b in s) for p in orders} - {frozenset(s)}
    assert len(copies) == {2: 2, 4: 29, 6: 6}[k]
    bad = set().union(*(check(k, s, t) for t in copies))
    print(k, len(copies), sorted({len(s ^ t) for t in copies}), sorted(bad))
    return bad


if __name__ == '__main__':
    assert set().union(*(run(k) for k in (2, 4, 6))) == {'five', 'base three'}
    for k in (16, 18):
        c = comb(k, k//2)
        sign = (-1)**(k//2)
        u, r = divmod(2**k-sign*c, k+1)
        assert r == 0
        u += max(0, sign)*c
        bound = 3*2**(k-1)-2*u
        assert bound == {16: 66368, 18: 360504}[k]
        print(k, u, bound)
