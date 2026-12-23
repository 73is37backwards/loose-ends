#!/usr/bin/env python3
"""Independent bounded diagnostics for Freiman's local AP-free theorem.

No numerical approximation: all positions, constraints and potential checks
use integers. This finite checker is supplementary to the Lean theorem.
"""

from itertools import product
from random import Random


def ap_free(gaps):
    pos = [0]
    for g in gaps:
        pos.append(pos[-1] + g)
    return all(pos[i] + pos[k] != 2 * pos[j]
               for i in range(len(pos))
               for j in range(i + 1, len(pos))
               for k in range(j + 1, len(pos)))


def valid_local(gaps, s):
    if any(g <= 0 for g in gaps):
        return False
    return all(ap_free(gaps[i:i+s-1]) for i in range(len(gaps)+1))


def pot(a, b, c):
    if (a, b, c) in {(2, 4, 1), (4, 1, 2)}:
        return -2
    if (a, b, c) in {(1, 2, 4), (1, 4, 1), (2, 1, 2),
                     (2, 4, 2), (4, 2, 1)}:
        return -1
    return 0


def check_potential():
    counts = {}
    total = 0
    for target in range(4, 11):
        slacks = []
        for a, b, c in product(range(1, target), repeat=3):
            d = target - a - b - c
            if d <= 0 or not ap_free([a, b, c, d]):
                continue
            total += 1
            slack = target - 9 - pot(b, c, d) + pot(a, b, c)
            assert slack >= 0
            slacks.append(slack)
        counts[target] = (len(slacks), min(slacks) if slacks else None)
    assert total == 40
    assert counts == {4: (0, None), 5: (0, None),
                      6: (0, None), 7: (0, None), 8: (4, 0),
                      9: (16, 0), 10: (20, 0)}
    # Omitting the potential would incorrectly require all sums >= 9.
    assert ap_free([1, 2, 4, 1]) and sum([1, 2, 4, 1]) == 8
    print("Potential: all 40 valid small compositions, counts and slacks pass.")


def forbidden_values(gaps, u, s):
    out = set()
    for i in range(max(0, u-s+2), u+1):
        for k in range(u+1, min(len(gaps), i+s-1)+1):
            for j in range(i+1, k):
                left = sum(gaps[i:j])
                right = sum(gaps[j:k])
                if u < j:
                    v = right - (left-gaps[u])
                else:
                    v = left - (right-gaps[u])
                if v > 0:
                    out.add(v)
    return out


def compress(gaps, s):
    cap = (s+1)**3 + 1
    g = list(gaps)
    assert valid_local(g, s)
    changes = 0
    for u in range(len(g)):
        if g[u] > cap:
            f = forbidden_values(g, u, s)
            assert len(f) < cap
            g[u] = next(v for v in range(1, cap+1) if v not in f)
            changes += 1
            assert valid_local(g, s)
    assert all(1 <= v <= cap and v <= w for v, w in zip(g, gaps))
    return g, changes


def check_compression():
    rng = Random(1977)
    cases = changes = 0
    for s in range(3, 10):
        for n in range(5, 25):
            for _ in range(4):
                # Build a valid input one gap at a time; large values are common.
                g = []
                for i in range(n):
                    while True:
                        v = rng.randrange(1, 4*((s+1)**3+1))
                        if ap_free((g+[v])[-(s-1):]):
                            g.append(v)
                            break
                gg, ch = compress(g, s)
                assert valid_local(gg, s)
                cases += 1
                changes += ch
    print(f"Compression: {cases} valid inputs, {changes} individual replacements pass.")


def check_period(word, s, expected_sum):
    assert sum(word) == expected_sum
    for i in range(len(word)):
        assert ap_free([word[(i+r) % len(word)] for r in range(s-1)])
    # An AP with index spacing the period occurs at length 2*period+1.
    i = 0
    assert not ap_free([word[(i+r) % len(word)] for r in range(2*len(word))])


def check_prefix():
    rng = Random(835)
    cases = 0
    for _ in range(1000):
        s = 5
        g = []
        for j in range(rng.randrange(4, 31)):
            while True:
                x = rng.randrange(1, 10)
                if ap_free((g+[x])[-(s-1):]):
                    g.append(x)
                    break
        for n in range(1, len(g)-2):
            assert 4*sum(g[:n+3]) >= 9*n-2
            cases += 1
    print(f"Prefix bound: {cases} exact checks pass.")


if __name__ == "__main__":
    check_potential()
    check_compression()
    check_period([1, 2], 4, 3)
    check_period([1, 2, 1, 5], 8, 9)
    check_prefix()
    print("Periodic constructions pass (next-length mutations rejected).")

