"""Numerical and exact checks for the counterexample to Pales' problem on Jensen differences.

A real number s + t*sqrt(2) with rational s, t is stored as the pair (s, t). Expected last line:
all checks passed
"""
import math
import random
from fractions import Fraction as Q

R2 = math.sqrt(2)


def F(x, y):
    return x * x * y / (x**4 + y * y) if (x, y) != (0, 0) else 0 * x


def real(z):
    return float(z[0]) + float(z[1]) * R2


def variation(func, a, d, rs):
    """Sum of slope differences at a + r d, divided by the length of d."""
    v = [func(a[0] + r * d[0], a[1] + r * d[1]) for r in rs]
    s = [(v[i + 1] - v[i]) / (rs[i + 1] - rs[i]) for i in range(len(rs) - 1)]
    return float(sum(abs(s[i + 1] - s[i]) for i in range(len(s) - 1))) / abs(real(d))


def bound(func, a, d, m=4000):
    """2 L / |d| with L an estimate of the maximum of the second derivative on [0, 1]."""
    e = 1e-4
    a, d = [tuple(map(float, z)) for z in (a, d)]
    g = lambda r: func(a[0] + r * d[0], a[1] + r * d[1])
    L = max(abs(g(k / m + e) - 2 * g(k / m) + g(k / m - e)) / e**2 for k in range(m + 1))
    return 2 * L / abs(real(d))


random.seed(1)
rnd = lambda: Q(random.randint(-12, 12), random.randint(1, 6))

# the variation over random rational partitions stays below the bound of Lemma 4
for trial in range(40):
    d = (rnd(), rnd())
    if d == (0, 0):
        continue
    s = Q(random.randint(0, 6), 6)
    a = (-s * d[0], -s * d[1]) if trial % 2 else (rnd(), rnd())  # half of the lines meet 0
    rs = sorted({Q(random.randint(0, 5040), 5040) for _ in range(60)} | {Q(0), Q(1)})
    assert variation(F, a, d, rs) <= 1.01 * bound(F, a, d) + 1e-9

# the values f(z_n) are constant although z_n -> 0
for eps in (Q(1), Q(1, 3), Q(2, 7)):
    for n in range(30):
        assert F(eps / 2**n / 2, eps / 4**n / 2) == 2 * eps / (eps**2 + 4)

# control: the same computation detects infinite variation, here for |x|^(1/2) across 0
root = lambda x, y: math.sqrt(abs(x))
vals = [variation(root, (Q(-1, 2), Q(0)), (Q(1), Q(0)),
                  [Q(0), Q(1, 2) - Q(1, m), Q(1, 2), Q(1, 2) + Q(1, m), Q(1)])
        for m in (10, 1000, 100000)]
assert vals[0] * 5 < vals[1] and vals[1] * 5 < vals[2]
print("all checks passed")
