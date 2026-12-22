#!/usr/bin/env python3
"""Exact finite diagnostics for the digit-box counterexample (not the general proof)."""
from itertools import product
import random


def subsets(items):
    for mask in range(1, 1 << len(items)):
        yield [a for i, a in enumerate(items) if mask >> i & 1]


def verify(L, n, exhaustive):
    M = L + 1
    powers = [M**i for i in range(n)]
    words = list(product(range(L), repeat=n))
    m = L**n
    encode = lambda a: sum(x * p for x, p in zip(a, powers))
    values = {a: encode(a) for a in words}
    A = set(values.values())
    B = {-p for p in powers}
    assert len(A) == m >= n == len(B)
    edges = [(values[a], -powers[i]) for a in words for i in range(n) if a[i] > 0]
    assert len(edges) == (L - 1) * L**(n - 1) * n
    assert {a + b for a, b in edges} <= A
    outside = [values[a] - powers[i] for a in words for i in range(n) if a[i] == 0]
    assert len(outside) == n * L**(n - 1) == len(set(outside))
    assert not set(outside) & A

    rng = random.Random(4900 + 100 * L + n)
    count = 0
    for J in subsets(range(n)):
        b = len(J)
        z = {a: sum(a[i] == 0 for i in J) for a in words}
        assert sum((L * za - b)**2 for za in z.values()) == m * b * (L - 1)
        subwords = subsets(words) if exhaustive else (
            [a for a in words if rng.randrange(3) != 0] for _ in range(80)
        )
        for U in subwords:
            T = sum(z[a] for a in U)
            assert len(U) * b <= m * (L - 1) + 2 * L * T
            assert len({values[a] - powers[i] for a in U for i in J}) >= T
            count += 1
    print(f"L={L}, n={n}: |A|={m}, |G|={len(edges)}, subset pairs={count}")
    return count


def main():
    cases = [(2, 1, True), (2, 2, True), (2, 3, True), (3, 2, True),
             (3, 3, False), (4, 3, False), (5, 4, False)]
    count = sum(verify(*case) for case in cases)
    # Negative controls: base L instead of L+1 makes signed digits collide;
    # including zero-digit pairs in G produces sums outside the cube.
    for L in range(2, 6):
        signed = list(product(range(-1, L), repeat=2))
        assert len({x + L*y for x, y in signed}) < len(signed)
        M = L + 1
        A = {x + M*y for x, y in product(range(L), repeat=2)}
        B = {-1, -M}
        assert not {a + b for a in A for b in B} <= A
    print(f"All checks passed: {count} subset pairs, two negative controls.")
    print("The identities above are exact finite checks, not a proof for all parameters.")


if __name__ == "__main__":
    main()
