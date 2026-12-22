#!/usr/bin/env python3
"""Exact finite checks of the quadratic proof's identities and counting bounds.

Run with Python 3; no dependencies. These checks do not prove the asymptotic
theorem or either of its published external inputs.
"""
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import combinations
from math import gcd
from random import Random


@lru_cache(None)
def divisors(n):
    return tuple(d for d in range(1, n + 1) if n % d == 0)


@lru_cache(None)
def mobius(n):
    return 1 if n == 1 else -sum(mobius(d) for d in divisors(n) if d < n)


@lru_cache(None)
def ramanujan(d, k):
    return sum(e * mobius(d // e) for e in divisors(gcd(d, k)))


def rough(p, R):
    return all(d >= R for d in divisors(p) if d > 1)


def variance(A, p):
    counts = Counter(x % p for x in A)
    return p * sum(v * v for v in counts.values()) - len(A) ** 2


def energy(A, d):
    # Independent character-sum evaluation via integer Ramanujan sums.
    return sum(ramanujan(d, (x - y) % d) for x in A for y in A)


def discrepancy_checks():
    cases = 0
    pairs = ((1, 2), (2, 2), (6, 2), (10, 3), (12, 4), (20, 5), (30, 2))
    for N in range(1, 11):
        for mask in range(1 << N):
            A = [x for x in range(N) if mask >> x & 1]
            E = {d: energy(A, d) for d in range(2, 31)}
            V = {p: variance(A, p) for p in range(1, 31)}
            assert all(e >= 0 for e in E.values())
            assert all(V[p] == sum(E[d] for d in divisors(p) if d > 1) for p in V)
            for Q, R in pairs:
                assert sum(Fraction(2 * E[d], 2 * N + 3 * d * Q)
                           for d in range(2, Q + 1)) <= len(A)
                P = [p for p in range(1, Q + 1) if rough(p, R)]
                assert sum(V[p] for p in P) <= (Fraction(Q * N, R) + Fraction(3 * Q * Q, 2)) * len(A)
                cases += 1
    return cases


def extraction_checks():
    rng = Random(741)
    cases = 0
    for n in range(4, 160):
        N = 3 * n
        for trial in range(20):
            c = [0] * n + [1] * n + [2] * n
            rng.shuffle(c)
            A = [[x for x in range(N) if c[x] == i] for i in range(3)]
            q = max(1, n // (12 + trial % 9))
            Q = 2 * q
            R = 2 + trial % 4
            P = [p for p in range(q, Q + 1) if rough(p, R) and 10 * p < 3 * n]
            L = (N + q - 1) // q
            good = set()
            energy_total = 0
            for p in P:
                C = [Counter(x % p for x in B) for B in A]
                energy_total += sum(variance(B, p) for B in A)
                for r in range(p):
                    if all(4 * p * D[r] >= 3 * n for D in C):
                        good.add((p, r))
            bad = sum(P) - len(good)
            assert bad * n * n <= 16 * Q * energy_total
            assert bad <= Fraction(144 * Q * Q, R) + Fraction(72 * Q ** 3, n)
            counts = Counter()
            rainbow_count = 0
            for d in range(1, (N + 1) // 2):
                mods = [p for p in P if d % p == 0]
                for a in range(N - 2 * d):
                    if c[a] != c[a+d] and c[a] != c[a+2*d] and c[a+d] != c[a+2*d]:
                        rainbow_count += 1
                        hits = [(p, a % p) for p in mods if (p, a % p) in good]
                        assert len(hits) <= L
                        counts.update(hits)
            assert good <= counts.keys()
            assert len(good) <= L * rainbow_count
            assert L * rainbow_count >= sum(P) - Fraction(144 * Q * Q, R) - Fraction(72 * Q ** 3, n)
            cases += 1
    return cases


def reject_normalisation_mutant():
    # Removing 1/p multiplies each variance by p.
    N, A, Q, R = 1, [0], 30, 2
    P = [p for p in range(1, Q + 1) if rough(p, R)]
    correct = sum(variance(A, p) for p in P)
    mutant = sum(p * variance(A, p) for p in P)
    rhs = (Fraction(Q * N, R) + Fraction(3 * Q * Q, 2)) * len(A)
    assert correct <= rhs < mutant
    return correct, mutant, rhs


if __name__ == "__main__":
    d = discrepancy_checks()
    e = extraction_checks()
    correct, mutant, rhs = reject_normalisation_mutant()
    print(f"Rough-modulus discrepancy: {d} cases passed")
    print(f"Balanced-colour extraction: {e} cases passed")
    print(f"Total: {d+e} exact tests passed")
    print(f"Normalisation mutant rejected: {mutant} > {rhs} (correct {correct})")
