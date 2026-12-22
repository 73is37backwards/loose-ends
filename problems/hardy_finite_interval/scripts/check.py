"""Numerical checks for the finite-interval Hardy constant. Requires numpy and scipy; takes a few seconds.

1. Theorem 1: 1/mu from the integral equation against a direct maximization of the quotient on a grid,
   by nonlinear power iteration, for several p, weights theta and lengths L. Control: the test tells
   the formula for L from the formula for 1.01 L.
2. Theorem 2: the limit 2 pi^2 (p-1)/p (p/kappa)^(p+2) and the shift by (p/kappa) c_p. Control: the
   coefficient pi^2 p^3 / (2 (p-1)^2) q^p agrees only for p = 2.
3. The short-interval asymptotics.
"""
import math

import numpy as np
from scipy.integrate import quad
from scipy.optimize import brentq


def passage(delta, p):
    """tau(delta) = int_0^infinity dy / (delta + 1 - p y + (p - 1) y^q)."""
    q = p / (p - 1)
    # the denominator in u = y - 1, without cancellation at u = 0
    g = lambda u: 1 / (delta + (p - 1) * (math.expm1(q * math.log1p(u)) - q * u))
    width = min(0.5, 30 * math.sqrt(delta))
    cuts = [-0.999999999999, -width, 0.0, width, 1.0]
    near = sum(quad(g, u, v, limit=500, epsabs=0, epsrel=1e-8)[0] for u, v in zip(cuts, cuts[1:]))
    # the rest in the variable v = ln u, split where the integrand changes behaviour
    turn = max(1.0, math.log(1 + delta) / q)
    far = [0.0, turn, turn + 30 / (q - 1)]
    tail = lambda v: math.exp(v) * g(math.exp(v))
    return near + sum(quad(tail, u, v, limit=500, epsabs=0, epsrel=1e-8)[0] for u, v in zip(far, far[1:]))


def constant(p, theta, L):
    ratio = p / (p - 1 - theta)
    f = lambda e: ratio * passage(math.exp(e), p) - L
    return ratio**p / (1 + math.exp(brentq(f, -20, 40)))


def direct(p, theta, L, n=8000):
    """Maximal quotient on (1, e^L) for functions of t = ln x, by nonlinear power iteration."""
    h = L / n
    x = np.exp((np.arange(n) + 0.5) * h)
    f = x ** (-(1 + theta) / p)
    for _ in range(3000):
        g = f * x
        mean = (np.cumsum(g) - g / 2) * h / x
        k = mean ** (p - 1) * x**theta
        dual = np.cumsum(k[::-1])[::-1] - k / 2
        new = (dual * h * x**-theta) ** (1 / (p - 1))
        new /= ((new**p * x ** (theta + 1)).sum() * h) ** (1 / p)
        done = np.max(np.abs(new - f) * x ** ((1 + theta) / p)) < 1e-10
        f = new
        if done:
            break
    g = f * x
    mean = (np.cumsum(g) - g / 2) * h / x
    return (mean**p * x ** (theta + 1)).sum() / (f**p * x ** (theta + 1)).sum()


worst, control = 0.0, math.inf
for p in (1.3, 2.0, 3.0, 4.5):
    for theta in (0.0, -1.0, 0.5 * (p - 1)):
        for L in (0.7, 3.0, 8.0):
            exact, grid = constant(p, theta, L), direct(p, theta, L)
            worst = max(worst, abs(grid / exact - 1))
            control = min(control, abs(grid / constant(p, theta, 1.01 * L) - 1))
assert worst < 1e-5 and control > 100 * worst, (worst, control)
print(f"exact formula: 36 cases, largest relative error {worst:.1e}; for 1.01 L at least {control:.1e}")

for p in (1.3, 1.7, 2.0, 3.0, 4.5):
    q = p / (p - 1)
    c = [passage(e, p) - math.pi * math.sqrt(2 / (q * e)) for e in (1e-6, 4e-6)]
    c_p = 2 * c[0] - c[1]
    for theta in (0.0, -1.0, 0.5 * (p - 1)):
        ratio, L = p / (p - 1 - theta), 400.0 * p / (p - 1 - theta)
        gap = ratio**p - constant(p, theta, L)
        limit = 2 * math.pi**2 * (p - 1) / p * ratio ** (p + 2)
        first, second = L**2 * gap / limit, (L - ratio * c_p) ** 2 * gap / limit
        assert abs(second - 1) < 1e-3 and abs(second - 1) < abs(first - 1) / 5 and abs(first - 1) < 0.02
        line = f"p = {p}, theta = {theta:.2f}: c_p = {c_p:.4f}; gap / prediction {first:.5f}, with shift {second:.5f}"
        if theta == 0:
            other = (L - ratio * c_p) ** 2 * gap / (math.pi**2 * p**3 / (2 * (p - 1) ** 2) * q**p)
            assert (abs(other - 1) < 1e-3) == (p == 2)
            line += f", with the other coefficient {other:.5f}"
        print(line)

for p, theta in ((1.5, 0.0), (3.0, 0.7)):
    L = 1e-3
    ratio = constant(p, theta, L) / (p**p / (p - 1) * (math.sin(math.pi / p) / math.pi) ** p * L**p)
    assert abs(ratio - 1) < 5e-3
    print(f"short interval, p = {p}, theta = {theta}: ratio {ratio:.5f}")
print("All checks passed")
