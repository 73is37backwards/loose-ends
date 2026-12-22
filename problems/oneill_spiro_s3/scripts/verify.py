#!/usr/bin/env python3
"""Independent geometric smoke test for the construction (not a proof).

Usage:  python3 verify.py           expected output:
            n=3..36: 57,222 selected pairs; 64,328 missing triangles
        python3 verify.py --wrong   must fail with AssertionError: (5, (0, 1, 2))
"""
from itertools import combinations
import argparse


def orientation(i, j, k):
    """Signed area determinant of points on the integer parabola."""
    return (j - i) * (k * k - i * i) - (k - i) * (j * j - i * i)


def crossing(p, q):
    a, b = p
    c, d = q
    return (orientation(a, b, c) * orientation(a, b, d) < 0
            and orientation(c, d, a) * orientation(c, d, b) < 0)


def makes_s3(e, f):
    common = set(e).intersection(f)
    if len(common) != 1:
        return False
    return crossing(tuple(x for x in e if x not in common),
                    tuple(x for x in f if x not in common))


def fan(n):
    return ({(0, 1, j) for j in range(2, n)}
            | {(0, i, i + 1) for i in range(2, n - 1)}
            | {(i, i + 1, i + 2) for i in range(1, n - 2)})


def verify(last, wrong=False):
    missing = 0
    pairs = 0
    for n in range(3, last + 1):
        chosen = fan(n)
        if wrong and n == 5:
            chosen.remove((0, 1, 2))
        if not wrong:
            assert len(chosen) == 3 * n - 8
        for e, f in combinations(chosen, 2):
            assert not makes_s3(e, f), (n, e, f)
            pairs += 1
        for e in combinations(range(n), 3):
            if e not in chosen:
                assert any(makes_s3(e, f) for f in chosen), (n, e)
                missing += 1
    print(f"n=3..{last}: {pairs:,} selected pairs; {missing:,} missing triangles")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--last", type=int, default=36)
    parser.add_argument("--wrong", action="store_true", help="remove a mandatory triangle at n=5")
    args = parser.parse_args()
    verify(args.last, args.wrong)

