"""Independent modular check of the even-stride theorem.

For every even stride 4 <= d <= 80, d != 6, every power 1 <= k <= 11 and every offset
0 <= r <= 12 it checks q | sum_{i=1}^{q} F_{r+di}^k for the odd base q = base(d, k) of the paper,
in one of two ways:

* direct: iterate the recurrence for i = 1, ..., q^a, for every a <= 4 with q^a <= 10000;
* doubling: if q > 10000, sum the powers of the k-th symmetric power of the step matrix by
  repeated doubling. This covers the nine large strides 46, 50, 54, 58, 62, 66, 70, 74, 78.
  The doubling method is also compared with the direct one whenever q <= 200.

Usage:  python3 even-strides-check.py            (about one second)
        python3 even-strides-check.py --wrong    (uses q + 2 instead of q; must fail)
Expected output:
  Verified 13,442 direct checks on 29 strides and 1,287 doubling checks on 9 strides.
"""
import sys
from math import comb

WRONG = "--wrong" in sys.argv[1:]


def fib(n, mod):
    a, b = 0, 1
    for _ in range(n):
        a, b = b, (a + b) % mod
    return a % mod, b % mod


def base(d, k):
    if d % 4 == 0:
        return 3 if k % 2 == 0 else 5
    a, b = 0, 1
    for _ in range(d // 2):
        a, b = b, a + b
    lucas = 2 * b - a
    return lucas if lucas % 2 else lucas // 4


def direct(d, k, r, n):
    c, e = fib(d, n)
    x, y = fib(r, n)
    total = 0
    for _ in range(n):
        x, y = ((e - c) * x + c * y) % n, (c * x + e * y) % n
        total = (total + pow(x, k, n)) % n
    return total


def product(a, b, n):
    columns = list(zip(*b))
    return [[sum(u * v for u, v in zip(row, col)) % n for col in columns] for row in a]


def symmetric_power(m, k, n):
    """Action of (x, y) -> m(x, y) on the monomials x^(k-j) y^j."""
    (a, b), (c, d) = m
    rows = []
    for j in range(k + 1):
        row = [0] * (k + 1)
        for s in range(k - j + 1):
            for t in range(j + 1):
                row[s + t] += (comb(k - j, s) * a ** (k - j - s) * b ** s
                               * comb(j, t) * c ** (j - t) * d ** t)
        rows.append([v % n for v in row])
    return rows


def doubling(d, k, n):
    """List of sum_{i=1}^{n} F_{r+di}^k modulo n for r = 0, ..., 12."""
    c, e = fib(d, n)
    step = symmetric_power(((e - c, c), (c, e)), k, n)
    size = range(k + 1)
    power, total = step, step                       # M^1 and M^1 + ... + M^1
    for bit in bin(n)[3:]:
        total = [[(u + v) % n for u, v in zip(p, q)]
                 for p, q in zip(total, product(power, total, n))]
        power = product(power, power, n)
        if bit == "1":
            power = product(power, step, n)
            total = [[(u + v) % n for u, v in zip(p, q)] for p, q in zip(total, power)]
    out = []
    for r in range(13):
        x, y = fib(r, n)
        out.append(sum(total[0][j] * pow(x, k - j, n) * pow(y, j, n) for j in size) % n)
    return out


def main():
    counts = {"direct": 0, "doubling": 0}
    strides = {"direct": set(), "doubling": set()}
    for d in range(4, 82, 2):
        if d == 6:
            continue
        for k in range(1, 12):
            q = base(d, k)
            assert q > 1 and q % 2
            q += 2 * WRONG
            if q > 10000:
                for r, value in enumerate(doubling(d, k, q)):
                    assert value == 0, (d, k, r, q, value)
                    counts["doubling"] += 1
                strides["doubling"].add(d)
                continue
            strides["direct"].add(d)
            if q <= 200:
                assert doubling(d, k, q) == [direct(d, k, r, q) for r in range(13)], (d, k, q)
            for a in range(1, 5):
                if q ** a > 10000:
                    break
                for r in range(13):
                    value = direct(d, k, r, q ** a)
                    assert value == 0, (d, k, r, a, q, value)
                    counts["direct"] += 1
    print(f"Verified {counts['direct']:,} direct checks on {len(strides['direct'])} strides and "
          f"{counts['doubling']:,} doubling checks on {len(strides['doubling'])} strides.")


if __name__ == "__main__":
    main()
