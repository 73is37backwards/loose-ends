"""Small exact checks for the residue-energy identity and sieve normalization.

These are supplementary tests, not the proof of the universal theorem.
Ramanujan sums evaluate the primitive Fourier energies without rounding.
"""
from fractions import Fraction
from math import gcd


def divisors(n):
    return [d for d in range(1, n + 1) if n % d == 0]


def mobius(n):
    if n == 1:
        return 1
    total = sum(mobius(d) for d in divisors(n) if d < n)
    return -total


def ramanujan(d, k):
    return sum(t * mobius(d // t) for t in divisors(gcd(d, k)))


def primitive_energy(a, d):
    return sum(ramanujan(d, x - y) for x in a for y in a)


def variance(a, p):
    counts = [sum(x % p == r for x in a) for r in range(p)]
    return Fraction(sum((p * c - len(a)) ** 2 for c in counts), p)


def main():
    identities = 0
    sieve_checks = 0
    for n in range(1, 9):
        for mask in range(1 << n):
            a = [i for i in range(n) if mask >> i & 1]
            energies = [0] + [primitive_energy(a, d) for d in range(1, 13)]
            assert all(e >= 0 for e in energies)
            for p in range(1, 13):
                assert variance(a, p) == sum(
                    energies[d] for d in divisors(p) if d > 1
                )
                identities += 1
                assert sum(
                    Fraction(2 * energies[d], 2 * n + 3 * d * p)
                    for d in range(1, p + 1)
                ) <= len(a)
                sieve_checks += 1

    # Incorrectly including the zero frequency in the variance decomposition fails.
    assert variance([0], 2) != sum(primitive_energy([0], d) for d in [1, 2])

    # The Axenovich–Fon-Der-Flaass threshold cannot be weakened to >=.
    # Their construction for n=6k-4, k=2, is a rainbow-free equality case.
    c = [0 if x % 2 == 1 and x <= 3 else 2 if x % 2 == 0 and x >= 6 else 1
         for x in range(1, 9)]
    assert min(c.count(i) for i in range(3)) == (len(c) + 4) // 6
    assert all(
        len({c[a], c[a + d], c[a + 2*d]}) < 3
        for a in range(len(c)) for d in range(1, len(c))
        if a + 2*d < len(c)
    )
    print(f"{identities} exact variance identities, {sieve_checks} weighted-sieve checks; both negative tests passed.")


if __name__ == "__main__":
    main()
