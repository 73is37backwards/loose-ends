#!/usr/bin/env python3
"""Independent floating-point checks (numpy, scipy). Diagnostics, not part of the proof.

The linear programs range over measures supported on a uniform grid. A measure they find is a
genuine one up to rounding, but "no measure" only means "no measure on that grid". Most random
frequency sets in check 1 are far from extremal; check 1b tests sets close to the extremal one.

Expected final line: "All checks passed". Runs in well under a minute.
"""
import math
import random

import numpy as np
from scipy.optimize import linprog

random.seed(20261222)


def defect(freqs, r, n=501):
    """min over grid probability measures on [0, r] of max_a |integral of cos(a x)|.

    This linear program is always feasible, so the solver must report an optimum.
    """
    x = np.linspace(0.0, r, n)
    c = np.cos(np.outer(freqs, x))
    k = len(freqs)
    ub = np.vstack([np.hstack([c, -np.ones((k, 1))]), np.hstack([-c, -np.ones((k, 1))])])
    eq = np.append(np.ones(n), 0.0)[None, :]
    res = linprog(np.append(np.zeros(n), 1.0), A_ub=ub, b_ub=np.zeros(2 * k), A_eq=eq,
                  b_eq=[1.0], bounds=(0, None), method="highs")
    assert res.status == 0, res.message
    return res.fun


def measure_exists(freqs, r, tol=1e-7):
    return defect(freqs, r) < tol


# 1. Theorem 1: no measure exists below the bound r^2 = 2 sum a^-2.
count = 0
smallest = math.inf
for _ in range(1500):
    m = random.randint(1, 6)
    kind = random.randrange(3)
    if kind == 0:
        freqs = [1 + random.choice([2, 6, 15]) * random.random() for _ in range(m)]
    elif kind == 1:
        freqs = [2 * j + 1 + (random.uniform(-0.6, 0.6) if j else 0) for j in range(m)]
    else:
        freqs = random.sample(range(3, 40), m)
    arr = np.array(freqs, float)
    d = defect(arr, 0.995 * math.sqrt(2 * np.sum(arr**-2.0)))
    assert d > 1e-7, (freqs, d)
    smallest = min(smallest, d)
    count += 1
print(f"inverse-square inequality: {count} frequency sets, smallest defect {smallest:.2e}")

# 1b. Near-extremal sets 1, 3, ..., 2L-1. A measure exists at radius pi/2, which approaches the
# bound as L grows; none is found just below the bound.
near = math.inf
ratios = []
for length in range(5, 41, 5):
    arr = np.array([2.0 * k + 1 for k in range(length)])
    bound = math.sqrt(2 * np.sum(arr**-2.0))
    assert bound < math.pi / 2 and measure_exists(arr, math.pi / 2)
    ratios.append(math.pi / 2 / bound)
    near = min(near, defect(arr, 0.995 * bound))
assert near > 1e-7 and max(ratios) < 1.021 and ratios[-1] < 1.003
print(f"near-extremal sets: attained radius / bound from {ratios[0]:.4f} to {ratios[-1]:.4f}, "
      f"smallest defect below the bound {near:.2e}")

# 2. Negative control: a constant 2.2 in place of 2 is refuted by odd frequencies.
odd = np.array([2.0 * k + 1 for k in range(12)])
wrong_radius = math.sqrt(2.2 * np.sum(odd**-2.0))
assert wrong_radius > math.pi / 2 and measure_exists(odd, math.pi / 2)
print("negative control: constant 2.2 rejected by odd frequencies")

# 3. Pointwise inequality q(1-s^2) + E(s) >= 1 - p^2/q^2 for 1 <= p <= q, |s| <= 1.
s = np.linspace(-1, 1, 2001)
low = math.inf
for q in np.concatenate([np.linspace(1, 12, 111), [20, 50, 200]]):
    for p in np.linspace(1, q, 60):
        e = np.exp(-q * (1 - s)) * np.cos(p * (1 - s)) + np.exp(-q * (1 + s)) * np.cos(p * (1 + s))
        low = min(low, float(np.min(q * (1 - s**2) + e - 1 + p * p / (q * q))))
assert low > -1e-12
print(f"pointwise kernel inequality: minimum margin {low:.3e}")

# 4. Theorem 4: critical radius for squares, in units of period one.
for N, K in [(1, 0), (1, 3), (2, 2), (3, 1), (3, 6), (4, 4), (5, 2)]:
    f = np.array([2 * math.pi * n * n for n in range(N, N + K + 1)])
    base = (min(N, K) + 1) / N**2
    lo, hi = base / (8 * math.e), base / 4 * 1.02
    assert not measure_exists(f, lo) and measure_exists(f, hi)
    for _ in range(14):
        mid = (lo + hi) / 2
        lo, hi = (lo, mid) if measure_exists(f, mid) else (mid, hi)
    ratio = 2 * hi / base
    assert 1 / (4 * math.e) <= ratio <= 0.5 * 1.02
    print(f"squares N={N} K={K}: M/((min(N,K)+1)/N^2) ~ {ratio:.4f} in [{1/(4*math.e):.4f}, 0.5]")

print("All checks passed")
