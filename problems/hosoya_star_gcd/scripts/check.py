"""Independent exact arithmetic check; the finite test is not a proof.
Run `python3 scripts/check.py` from the problem directory.
"""
from math import gcd


def seq(a, b, last):
    g = [0, a, b]
    while len(g) <= last:
        g.append(g[-1] + g[-2])
    return g


def gcds(a, b, m, n, s, g=None):
    if g is None:
        g = seq(a, b, max(m + 2*s, n))
    x, y = [g[m+i*s] for i in range(3)], [g[n-i*s] for i in range(3)]
    A = gcd(x[1]*y[2], x[0]*y[0], x[2]*y[1])
    B = gcd(x[0]*y[1], x[2]*y[2], x[1]*y[0])
    gx, gy = gcd(x[0], x[1]), gcd(y[0], y[1])
    X, Y = [z//gx for z in x], [z//gy for z in y]
    L = seq(1, 3, s)[s]
    expected = (gx*gy*gcd(X[2], Y[2], L*L), gx*gy*gcd(X[0], Y[0], L*L))
    assert (A, B) == expected, (a, b, m, n, s, (A, B), expected)
    assert gcd(A, B) == gx*gy*gcd(X[0], Y[0], L)
    return A, B, 0 in x+y


def main():
    count = unequal = zero = 0
    for a in range(-10, 11):
        for b in range(-10, 11):
            if a == b == 0:
                continue
            g = seq(a, b, 45)
            for s in range(1, 11):
                for m in range(1, 26):
                    for n in range(2*s+1, 31):
                        A, B, has_zero = gcds(a, b, m, n, s, g)
                        count += 1
                        unequal += A != B
                        zero += has_zero
    assert gcds(1, 1, 11, 13, 3)[:2] == (1, 1)
    assert seq(1, 1, 12)[12] % 16 == 0  # Mutant single-modulus condition fails.
    assert gcds(9, 1, 13, 13, 6)[:2] == (9, 27)
    assert gcds(16, 3, 13, 13, 6)[:2] == (128, 256)
    assert (count, unequal, zero) == (2090000, 9396, 44904)
    print(f"{count} stars checked; {unequal} unequal; {zero} contain zero coordinates; all exact identities passed.")


if __name__ == '__main__':
    main()
