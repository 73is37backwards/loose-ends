#!/usr/bin/env python3
"""Floating-point checks (numpy). Diagnostics, not part of the proof.

1. Window inequality (Lemma 6) for the literal ratio of random discrete laws, so with atoms, at
   sampled points. Control: without its hypothesis on second differences it fails.
2. The formula R = 2 int v(z-t) exp(-D(t)) dt of Section 4 against a direct evaluation of the
   literal ratio for a fine discretization. Control: the formula without the factor 2 fails.
3. With that formula, the law of Theorem 1(ii) for phi = sqrt(z) log(z). Control: K = 1/2.
4. With that formula, the rate of exp(-z^(3/2)), and R <= 2/T for a law of infinite mean.
Expected final line: "All checks passed". Runs in a few seconds.
"""
import math

import numpy as np

rng = np.random.default_rng(20261222)


def ratio_discrete(x, p, z):
    """The literal ratio for the law sum p_i delta_{x_i}; exact up to rounding."""
    s, m = x[:, None] + x[None, :], np.minimum(x[:, None], x[None, :])
    w = p[:, None] * p[None, :]
    big = s >= 2 * z
    return w[big & (m <= z)].sum() / w[big & (m >= z)].sum()


# 1. R(z) >= (2/e) (H(z) - H(z-s)) whenever H(z+t) + H(z-t) - 2H(z) <= 1 on (0, s].
tested, worst, unrestricted = 0, math.inf, math.inf
for _ in range(400):
    n = int(rng.integers(4, 40))
    x = np.sort(rng.choice(4 * n, n, replace=False)).astype(float)  # atoms at integers
    h = np.cumsum(rng.exponential(rng.choice([0.1, 0.5, 2.0]), n) * (1 + rng.random() * np.arange(n) / n))
    tails = np.exp(-np.concatenate([[0.0], h[:-1]]))
    p = tails - np.append(tails[1:], 0.0)

    def hazard(y):
        i = np.searchsorted(x, y, side="left")  # P(X >= y) is tails[i]
        return -np.log(tails[np.minimum(i, n - 1)])

    for z in rng.choice(np.arange(1, 4 * int(x[-1])) / 4, 6):
        if z > x[-1]:
            continue
        # H is constant on ((k-1), k], so quarter steps and points just beside them suffice.
        t = np.arange(1, int(4 * min(x[-1] - z, z)) + 1) / 4
        if not len(t):
            continue
        grid = np.sort(np.concatenate([t - 1e-7, t, t + 1e-7]))
        grid = grid[(grid <= min(x[-1] - z, z))]
        r = ratio_discrete(x, p, z)
        full = float(hazard(z) - hazard(z - grid[-1]))  # largest window, hypothesis ignored
        if full > 1e-9:
            unrestricted = min(unrestricted, r / (2 / math.e * full))
        ok = hazard(z + grid) + hazard(z - grid) - 2 * hazard(z) <= 1
        stop = len(grid) if ok.all() else int(np.argmin(ok))
        if stop == 0:
            continue
        gain = float(hazard(z) - hazard(z - grid[stop - 1]))
        if gain > 1e-9:
            worst = min(worst, r / (2 / math.e * gain))
            tested += 1
assert tested > 300 and worst >= 1 - 1e-9
assert unrestricted < 1
print(f"window inequality: {tested} windows, smallest quotient {worst:.3f}; "
      f"without the hypothesis {unrestricted:.3f}")


def ratio_density(v, z, n=200001):
    """2 int_0^z v(z-t) exp(-D(t)) dt by the trapezoidal rule."""
    t = np.linspace(0, z, n)
    left, right = v(z - t), v(z + t)
    step = t[1]
    dd = right - left
    d = np.concatenate([[0], np.cumsum((dd[1:] + dd[:-1]) / 2) * step])
    f = left * np.exp(-d)
    return 2 * step * (f.sum() - (f[0] + f[-1]) / 2)


# 2. T(x) = exp(-x^(3/2)) on a grid of step 1/200, atoms at midpoints, against the formula.
errors, wrong = [], []
for z in (0.5, 1.0, 2.0, 3.0):
    edge = np.arange(0, 2401) / 200
    tail = np.exp(-edge**1.5)
    direct = ratio_discrete((edge[1:] + edge[:-1]) / 2, tail[:-1] - tail[1:], z)
    formula = ratio_density(lambda u: 1.5 * np.sqrt(u), z)
    errors.append(abs(formula / direct - 1))
    wrong.append(abs(formula / 2 / direct - 1))
assert max(errors) < 0.03 < min(wrong)
print(f"formula for R: largest relative error {max(errors):.4f}; without the factor 2: {min(wrong):.3f}")

# 3. phi(z) = sqrt(z) log z, so int_z^infinity phi^-2 = 1/log z. Here phi(z0) >= 4 for z0 = 8.
Z0 = 8.0
phi = lambda z: np.sqrt(z) * np.log(z)


def hazard_rate(K):
    tail0 = 1 / math.log(Z0)
    return lambda u: 1 / (K * np.where(u >= Z0, 1 / np.log(np.maximum(u, Z0)),
                                       tail0 + (Z0 - np.minimum(u, Z0)) / phi(Z0) ** 2))


quot = [ratio_density(hazard_rate(64), z) / phi(z) for z in np.geomspace(Z0, 1e6, 60)]
weak = [ratio_density(hazard_rate(0.5), z) / phi(z) for z in np.geomspace(Z0, 1e6, 60)]
assert max(quot) <= 1 < max(weak)
print(f"construction: max R/phi = {max(quot):.3f} with K=64; control K=1/2 gives {max(weak):.3f}")

# 4. Examples.
r = [ratio_density(lambda u: 1.5 * np.sqrt(u), z) / z**0.75 for z in (1e2, 1e3, 1e4)]
assert abs(r[-1] - math.sqrt(3 * math.pi)) < 0.02
heavy = [ratio_density(lambda u: 0.5 / (1 + u), z) / (2 * math.sqrt(1 + z)) for z in (10, 100, 1000, 1e4)]
assert max(heavy) <= 1
print(f"exp(-z^1.5): R/z^0.75 -> {r[-1]:.3f} (limit sqrt(3 pi) = {math.sqrt(3*math.pi):.3f}); "
      f"infinite mean: R T/2 <= {max(heavy):.3f}")
print("All checks passed")
