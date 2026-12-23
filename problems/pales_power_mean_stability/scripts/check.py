"""Numerical checks for the stability of power means, in logarithmic (additive) form.

Measures live on the integers and are stored as {point: weight}. Expected last line:
all checks passed
"""
import math
import random


def conv(m, n):
    r = {}
    for x, a in m.items():
        for y, b in n.items():
            r[x + y] = r.get(x + y, 0.0) + a * b
    return r


def inverse(psi, value, lo, hi):
    for _ in range(200):
        mid = (lo + hi) / 2
        lo, hi = (mid, hi) if psi(mid) < value else (lo, mid)
    return (lo + hi) / 2


def E(psi, m):
    return inverse(psi, sum(w * psi(x) for x, w in m.items()), min(m), max(m))


def K(m, p):
    if p == 0:
        return sum(w * x for x, w in m.items())
    return math.log(sum(w * math.exp(p * x) for x, w in m.items())) / p


def rand_measure():
    pts = random.sample(range(-3, 4), random.randint(2, 4))
    w = [random.random() ** 4 + 1e-6 for _ in pts]
    return {x: a / sum(w) for x, a in zip(pts, w)}


random.seed(3)
# psi lies between e^(-1/2) e^t and e^(1/2) e^t and is increasing, so E is within 1 of K_1
psi = lambda t: math.exp(t + 0.5 * math.sin(3 * math.log(1 + t * t) / 2))
worst = 0.0
for _ in range(40):
    m = rand_measure()
    total, power = 0.0, m
    for k in range(6):  # powers 1, 2, 4, ..., 64
        square = conv(power, power)
        defect = abs(E(psi, square) - 2 * E(psi, power))
        assert defect <= 3
        total += defect / 2 ** (k + 1)
        power = square
    # telescoping: |E(m) - E(m^64)/64| <= sum of defects, and E(m^64)/64 is within 1/64 of K_1
    assert abs(E(psi, m) - K(m, 1)) <= total + 1 / 64 + 1e-9
    worst = max(worst, abs(E(psi, m) - K(m, 1)))
assert worst > 0.05  # the mean is not a power mean

# K_1 of a mixture depends only on the values of K_1 on the two parts (Lemma 4)
for _ in range(20):
    m, n, t = rand_measure(), rand_measure(), random.random()
    lhs = math.log(sum((1 - t) * w * math.exp(x) for x, w in m.items())
                   + sum(t * w * math.exp(x) for x, w in n.items()))
    rhs = math.log((1 - t) * math.exp(K(m, 1)) + t * math.exp(K(n, 1)))
    assert abs(lhs - rhs) < 1e-9

# control: for psi(t) = t^3 the defect for a measure and a point mass is not bounded
cube = lambda t: t ** 3
shift = [abs(E(cube, conv({0: 0.5, 2 * s: 0.5}, {-s: 1.0})) - E(cube, {0: 0.5, 2 * s: 0.5}) + s)
         for s in (1, 10, 100)]
assert shift[2] > 9 * shift[1] > 80 * shift[0]
print("all checks passed")
