"""Checks for the archived stability.tex. Run python3 check_stability.py without -O.

Expect 59049 up/down tests, 96 signed perturbations, 6561 median
tests, and 40 sparse reconstructions. The four-point and tied-median
controls must fail their stronger claims. No theorem relies on sampling.
"""
from collections import defaultdict
from itertools import combinations, product, permutations
from math import comb, isqrt
from functools import reduce
from random import Random


def layer(v, j):
    return [frozenset(s) for s in combinations(v, j)]


def down(f):
    ans = defaultdict(int)
    for s, w in f.items():
        for x in s:
            ans[s-{x}] += w
    return {s: w for s, w in ans.items() if w}


def up(f, v):
    ans = defaultdict(int)
    for s, w in f.items():
        for x in v-s:
            ans[s|{x}] += w
    return {s: w for s, w in ans.items() if w}


def q(f):
    return sum(a*(a-1) for a in f.values())


def check_up():
    v = set(range(5))
    sets = layer(v, 2)
    counts = [0, 0]
    for weights in product((-1, 0, 1), repeat=10):
        f = dict(zip(sets, weights))
        a, b = q(up(f, v)), q(down(f))
        assert a == b + q(f)
        if a == 0:
            counts[0] += 1
            assert q(f) == b == 0
    # At exactly 2j points the implication fails on a balanced four-cycle.
    v.remove(4)
    for weights in product((-1, 0, 1), repeat=6):
        f = dict(zip(layer(v, 2), weights))
        counts[1] += int(q(up(f, v)) == 0 and q(f) > 0)
    assert counts[1] > 0
    print('up test', 3**10, 'Boolean outputs', counts[0], 'counterexamples on four', counts[1])


def check_projection():
    k = 4
    v = set(range(2*k))
    system = {b: 1 for b in layer(v, k) if not reduce(int.__xor__, b)}
    assert len(system) == 14
    faces = {f: 1 for f in layer(v, k-1)}
    assert down(system) == faces
    counts = set()
    forced = 0
    for perm in permutations(range(k)):
        pairs = [(i, k+perm[i]) for i in range(k)]
        for m in (-3, -1, 1, 2):
            z = defaultdict(int, system)
            for bits in product(range(2), repeat=k):
                t = frozenset(pairs[i][b] for i, b in enumerate(bits))
                z[t] += m*(-1)**sum(bits)
            assert down(z) == faces
            assert up(z, v) == {s: 1 for s in layer(v, k+1)}
            bad = {a for a, val in z.items() if val not in (0, 1)}
            counts.add(len(bad))
            for a in bad:
                y = v-a
                proj = {b-a for b in bad}
                for j in range((k+1)//2):
                    rows = layer(a, j)
                    cols = layer(y, j)
                    marked = set()
                    for i in rows:
                        w = {s: z[(a-i)|s] for s in cols}
                        marked.update(s for s, val in up(w, y).items() if val not in (0, 1))
                    for s in marked:
                        assert s in proj or any(s|{u} in proj for u in y-s)
                        forced += int(s not in proj)
                    for l in layer(y, 2*j+1):
                        if any(s in proj and s <= l for s in cols):
                            assert any(s <= l for s in marked)
                    c = [sum(len(s) == h for s in proj) for h in range(k+1)]
                    assert (k-j)*c[j] <= (j+1)*comb(2*j+1, j)*(c[j+1]+(j+2)*c[j+2])
                for t in layer(y, 2):
                    assert any(len(j) in (1, 2) and 2*len(j-t) <= len(j) for j in proj)
    assert forced > 0
    print('two-step witnesses', forced)
    print('signed perturbations', 4*24, 'exception counts', sorted(counts))


def subsets(mask):
    full = mask
    while mask:
        yield mask
        mask = (mask-1) & full
    yield 0


def bits(mask):
    while mask:
        yield mask & -mask
        mask &= mask-1


def invert(moment, mask):
    w = {i: moment.get(i, 0) for i in subsets(mask)}
    for bit in bits(mask):
        for i in subsets(mask ^ bit):
            w[i] -= w[i | bit]
    return w


def median_step(moment, mask):
    w = invert(moment, mask)
    values = sorted((-1)**((i ^ mask).bit_count()) * a for i, a in w.items())
    moment[mask] = -values[len(values)//2]
    return invert(moment, mask)


def check_median():
    # Entire four-dimensional cube, all ternary proper moments at orders
    # zero and one and three selected pairs. Vary the missing moment too.
    mask = 15
    for data in product((-1, 0, 1), repeat=8):
        m = dict(zip((0, 1, 2, 4, 8, 3, 5, 6), data))
        f = median_step(m, mask)
        x = sum(map(abs, f.values()))
        total = 0
        for bit in bits(mask):
            g = invert(m, mask ^ bit)
            assert all(f[i]+f[i | bit] == a for i, a in g.items())
            total += sum(map(abs, g.values()))
        assert x <= total
        # x(4-log2 x) <= total, using exact integer arithmetic.
        if x and 4*x > total:
            assert 2**(4*x-total) <= x**x
        for h in range(-2, 3):
            assert sum(abs(a+h*(-1)**i.bit_count()) for i, a in f.items()) >= x
    # Two distinct distributions with identical proper moments.
    even = {i for i in range(16) if i.bit_count() % 2 == 0}
    odd = set(range(16))-even
    assert all(sum(i & a == a for i in even) == sum(i & a == a for i in odd)
               for a in range(15))
    print('median tests', 3**8, 'ambiguous at support', len(even))


def check_recovery():
    # Start with a signed k-layer vector. Discard it and all moments
    # above order k/2. Reconstruct from the face sums alone.
    rng = Random(835)
    for k in (4, 6):
        v = (1 << (2*k))-1
        blocks = [b for b in range(v+1) if b.bit_count() == k]
        for trial in range(20):
            f = {b: rng.choice((-2, -1, 1, 2))
                 for b in rng.sample(blocks, 1+trial % (2**(k//2)-1))}
            g = defaultdict(int)
            for b, a in f.items():
                for x in bits(b):
                    g[b ^ x] += a
            m = {}
            for b in range(v+1):
                if b.bit_count() <= k//2:
                    val = sum(a for i, a in g.items() if b & i == b)
                    m[b], rem = divmod(val, k-b.bit_count())
                    assert not rem
                else:
                    median_step(m, b)
            assert {b: a for b, a in invert(m, v).items() if a} == f
    print('reconstructed', 40)


def check_constants():
    k = 65536
    assert all((k+1) % i for i in range(2, isqrt(k+1)+1))
    assert 4*k*k*2**64 == 2**98
    assert 16*98 < k//32 and 65*1001 <= k
    for k in range(32, 513):
        h = k//32
        d = 2*h
        for j in (d, d+1):
            a = (j+1)//2
            assert comb(j, a)*(2*d)**a*2**h <= k**a
    print('first threshold k=65536, 2^64 blanks, R=1568, h=2048')


if __name__ == '__main__':
    check_up()
    check_projection()
    check_median()
    check_recovery()
    check_constants()
