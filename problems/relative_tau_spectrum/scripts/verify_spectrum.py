"""Cross-check the index test against exhaustive modular power-root tests."""
from functools import lru_cache
from itertools import combinations_with_replacement
from math import gcd, prod
from sympy import Poly, cyclotomic_poly, divisors, factorint, symbols

X = symbols("X")


@lru_cache(None)
def coeffs(m):
    return tuple(map(int, Poly(cyclotomic_poly(m, X), X).all_coeffs()))


def evaluate(m, x, t):
    a = 0
    for v in coeffs(m):
        a = (a*x + v) % t
    return a


def check(indices, bound):
    families = [ms for j in (1, 2, 3) for ms in combinations_with_replacement(indices, j)]

    @lru_cache(None)
    def choices(q, D):
        if q == 2:
            return (({1, 2}, {m for m in indices if m >= 4 and m & (m-1) == 0}),)
        return tuple(({r}, {m for m in indices if m > r and m % r == 0
                            and set(factorint(m//r)) == {q}})
                     for r in divisors((q-1)//D))

    positive = total = 0
    for t in range(2, bound+1):
        primes = factorint(t)
        D = gcd(*(q-1 for q in primes))
        points = sorted({pow(x, D, t) for x in range(1, t) if gcd(x, t) == 1})
        values = {m: [evaluate(m, y, t) for y in points] for m in indices}
        for ms in families:
            expected = any(prod(row) % t == 0 for row in zip(*(values[m] for m in ms)))
            actual = all(any(any(m in direct for m in ms) or sum(m in opts for m in ms) >= k
                             for direct, opts in choices(q, D)) for q, k in primes.items())
            if actual != expected:
                raise ValueError((t, ms, actual, expected))
            positive += expected
            total += 1
    return total, positive


if __name__ == "__main__":
    mixed = tuple(m for m in range(2, 37) if len(factorint(m)) >= 2)
    a = check(mixed, 180)
    b = check(tuple(range(1, 23)), 128)
    assert a == (203881, 55) and b == (291973, 65255)
    n = 2**6 * 3**4 * 11**4
    assert (evaluate(10, n, 175)**2 * evaluate(21, n, 175)) % 175 == 0
    assert evaluate(10, n, 175)*evaluate(21, n, 175) % 175 != 0
    print("mixed indices (tested, positive):", a)
    print("all indices (tested, positive):", b)
    print("multiplicity control passed")
