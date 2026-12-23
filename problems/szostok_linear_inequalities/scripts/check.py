"""Numerical checks of the counterexample (they are not part of the proof).

Usage: python3 check.py        (a few seconds; standard library only)

F(x) = exp(l_c(x)) with c = n! L, where n is the least number with n! x an integer, and
l_c(x) = inf_{s >= c} (s x + s^2/4), that is, -x^2 if x <= -c/2 and c x + c^2/4 otherwise.
For K = 2, 4, 6:
1. the sum of a_j F(x + j h) is nonnegative at random rational x, h, for steps of both signs;
2. Delta_h^K F(-K h) < 0 for h = 1/m! with some small m;
3. control: with the coefficients of (w - 1)^K, whose last but one coefficient is negative, the same
   test finds negative sums.
Terms are compared after division by the largest one, so there is no overflow.
"""
import math
import random
from fractions import Fraction

random.seed(20261223)


def level(x):
    n = 0
    while math.factorial(n) % x.denominator:
        n += 1
    return n


def log_f(x, L):
    c, t = math.factorial(level(x)) * L, float(x)
    return -t * t if t <= -c / 2 else c * t + c * c / 4


def scaled_sum(coeffs, x, h, L):
    logs = [log_f(x + j * h, L) for j in range(len(coeffs))]
    top = max(logs)
    return sum(a * math.exp(v - top) for a, v in zip(coeffs, logs))


def random_point():
    q = random.choice([1, 2, 3, 4, 5, 6, 8, 10, 12, 24, 30, 60])
    r = random.choice([1, 2, 3, 4, 5, 6, 8, 12])
    return Fraction(random.randint(-8 * q, 8 * q), q), Fraction(random.randint(-4 * r, 4 * r), r)


for K in (2, 4, 6):
    diff = [(-1) ** (K - i) * math.comb(K, i) for i in range(K + 1)]
    a = [diff[j // 2] for j in range(2 * K + 2)]
    L = max(8.0, math.log(max(2 ** (K + 1), sum(map(abs, a)))))
    points = [random_point() for _ in range(40000)]
    worst = min(scaled_sum(a, x, h, L) for x, h in points)
    assert worst >= 0
    m, value = next((m, v) for m in range(1, 8)
                    if (v := scaled_sum(diff, -K * Fraction(1, math.factorial(m)),
                                        Fraction(1, math.factorial(m)), L)) < 0)
    control = min(scaled_sum(diff, x, h, L) for x, h in points)
    assert control < -0.5
    print(f"K={K}: smallest scaled sum {worst:.3g} >= 0; difference at h=1/{m}! is {value:.3g} < 0; "
          f"control {control:.3g} < 0")
print("all checks passed")
