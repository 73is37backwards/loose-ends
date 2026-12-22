"""Numerical checks for `Total variation and the truncated Hilbert transform`.

Requires numpy, scipy and mpmath.  Run: python3 check.py  (a few seconds)
Supporting evidence only; the proofs are in the paper and in Lean.
"""
import math

import mpmath as mp
import numpy as np
from scipy.special import eval_legendre


def parts(n, theta, bump=True):
    """h, h' for h = cos(6 n t) g(t)^2, or h = cos(6 n t) if bump is False."""
    c, s = np.cos(6 * n * theta), np.sin(6 * n * theta)
    if not bump:
        return c, -6 * n * s
    a = n - 1 - 2 * np.arange(n)
    g = np.cos(np.outer(theta, a)).mean(axis=1)
    dg = -(np.sin(np.outer(theta, a)) * a).mean(axis=1)
    return c * g**2, -6 * n * s * g**2 + 2 * c * g * dg


def norms(n, p, bump=True):
    """||phi'||_p and ||phi||_2 on (-1, 1), midpoint rule in theta."""
    m = 400 * n + 2000
    t = -np.pi / 2 + np.pi * (np.arange(m) + 0.5) / m
    h, dh = parts(n, t, bump)
    d = np.abs(np.cos(t) * (-3 * np.sin(t) * h + np.cos(t) * dh))
    w = np.pi / m
    return (np.sum(d**p * np.cos(t)) * w) ** (1 / p), math.sqrt(np.sum(np.cos(t) ** 7 * h**2) * w), d.max()


def cauchy(n, u, bump=True, freq=6, k=None):
    """int phi(v) / (u - v) dv, or int phi(v) v^k dv, exponentially accurate periodic rule."""
    m = 40 * n + 400
    tot = mp.mpf(0)
    for j in range(m):
        t = 2 * mp.pi * (j + mp.mpf(1) / 3) / m
        s = mp.sin(t)
        g = mp.sin(n * t) / (n * s) if bump else 1
        tot += mp.cos(t) ** 4 * mp.cos(freq * n * t) * g**2 * (s**k if k is not None else 1 / (u - s))
    return tot * mp.pi / m


def check_bump():
    for n in (1, 3, 9, 21, 45, 101):
        tv, l2, sup = norms(n, 1)
        assert tv <= 22 * math.pi and sup <= 11 * n and l2**2 >= 1 / (40000 * n)
    for n in (3, 7):
        assert max(abs(cauchy(n, 0, k=k)) for k in range(n)) < mp.mpf(10) ** -40
        # with a low frequency in place of 6 n the orthogonality must fail
        assert abs(cauchy(n, 0, freq=0, k=0)) > 1e-3
    print("bump: orthogonality and the three norm bounds hold")


def check_decay():
    rows = []
    for n in (5, 9, 17, 33, 65):
        tv, l2, _ = norms(n, 1)
        ratio = tv / l2
        h = abs(cauchy(n, mp.mpf(2))) / mp.pi
        assert h <= mp.mpf(2) ** -n * l2
        rows.append((n, ratio, float(-mp.log(h / l2))))
        print(f"  n={n:3d}  TV/L2={ratio:8.3f}  -log(|Hf(2)|/L2)={rows[-1][2]:9.3f}"
              f"  /ratio={rows[-1][2]/ratio:7.3f}  /ratio^2={rows[-1][2]/ratio**2:.4f}")
    slopes = [math.log(b[2] / a[2]) / math.log(b[1] / a[1]) for a, b in zip(rows, rows[1:])]
    print("  local powers of the ratio:", " ".join(f"{x:.3f}" for x in slopes))
    # power 2 is Theorem 2.4 of the source; its conjecture would force powers tending to at most 1
    assert all(a < b for a, b in zip(slopes, slopes[1:])) and 1.85 < slopes[-1] < 2.05
    print("decay: the exponent grows like the square of the ratio, not linearly")
    # control: for functions oscillating on the whole interval the power is 1
    rows = []
    for n in (9, 17, 33, 65):
        tv, l2, _ = norms(n, 1, bump=False)
        h = abs(cauchy(n, mp.mpf(2), bump=False)) / mp.pi
        rows.append((tv / l2, float(-mp.log(h / l2))))
    slopes = [math.log(b[1] / a[1]) / math.log(b[0] / a[0]) for a, b in zip(rows, rows[1:])]
    assert abs(slopes[-1] - 1) < 0.05
    print("control: without localisation the power is", f"{slopes[-1]:.3f}")


def check_powers():
    for p in (1.0, 1.25, 1.5, 2.0):
        r = [norms(n, p)[0] / norms(n, p)[1] for n in (65, 129, 257)]
        slope = math.log(r[2] / r[1]) / math.log(257 / 129)
        assert abs(slope - (1.5 - 1 / p)) < 0.02, (p, slope)
    for p in (2.0, 4.0):
        r = [norms(n, p, False)[0] / norms(n, p, False)[1] for n in (64, 128)]
        assert abs(math.log2(r[1] / r[0]) - 1) < 0.02
    print("powers: the ratio grows like n^(3/2-1/p) for p <= 2 and like n for p >= 2")


def check_projection():
    x, w = np.polynomial.legendre.leggauss(3000)
    t = np.linspace(-1, 1, 4001)
    kmax = 400
    P = np.array([eval_legendre(k, t) for k in range(kmax + 2)])
    k = np.arange(1, kmax + 1)[:, None]
    u = k * (k + 1) * (P[:-2] - P[2:])[0:kmax] / (2 * k + 1)     # (1-t^2) P_k'
    assert np.all(u**2 <= k * (1 + 1e-9))
    coeff2 = (k + 0.5) * (u / (k * (k + 1))) ** 2
    full = np.array((1 - t) - (1 - t) ** 2 / 2)                  # ||1_(t,1)||^2 minus the mean part
    for n in (1, 2, 3, 5, 10, 40, 150):
        tail = full - coeff2[: n - 1].sum(axis=0)
        assert tail.max() <= 1 / n + 1e-9, (n, tail.max())
        assert tail.max() >= 0.2 / n                             # the power 1/2 is the right one
    rng = np.random.default_rng(0)
    V = np.array([math.sqrt(j + 0.5) * eval_legendre(j, x) for j in range(60)])
    for p in (1.0, 1.3, 1.6, 2.0):
        for _ in range(200):
            c0, s0, a = rng.uniform(-1, 1), 10 ** rng.uniform(-1.5, 0.3), rng.uniform(0, 40)
            f = np.tanh((x - c0) / s0) * np.cos(a * x)
            df = np.cos(a * x) / np.cosh((x - c0) / s0) ** 2 / s0 - a * np.tanh((x - c0) / s0) * np.sin(a * x)
            n = int(rng.integers(1, 60))
            c = V[:n] @ (w * f)
            err = math.sqrt(np.sum(w * (f - c @ V[:n]) ** 2))
            size = np.sum(w * np.abs(df) ** p) ** (1 / p)
            assert err <= n ** (1 / p - 1.5) * size + 1e-9
    # the power cannot be improved: for a jump of width 1/n the normalised quotient stays constant
    V = np.array([math.sqrt(j + 0.5) * eval_legendre(j, x) for j in range(400)])
    for p in (1.0, 1.3, 1.6, 2.0):
        quot = []
        for n in (100, 200, 400):
            f, df = np.tanh(n * x), n / np.cosh(np.minimum(n * np.abs(x), 300)) ** 2
            c = V[:n] @ (w * f)
            err = math.sqrt(np.sum(w * (f - c @ V[:n]) ** 2))
            quot.append(err * n ** (1.5 - 1 / p) / np.sum(w * df**p) ** (1 / p))
        assert max(quot) < 1.02 * min(quot) and max(quot) <= 1, (p, quot)
    print("projection: Proposition 6 holds in all samples, and its power is sharp")


if __name__ == "__main__":
    mp.mp.dps = 220  # |Hf(2)| is about 1e-153 for n = 65
    check_bump()
    check_decay()
    check_powers()
    check_projection()
    print("All checks passed")
