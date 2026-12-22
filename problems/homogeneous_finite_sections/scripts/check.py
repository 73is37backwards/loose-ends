"""Numerical checks for finite sections with homogeneous kernels. Requires numpy and scipy; takes about 15 seconds.

1. Convolution form: L^2 (mass - norm on L_p(0, L)) for four kernels, three of them not symmetric, against
   2 pi^2 spread / (p q). The norm is computed by nonlinear power iteration on a grid, and the limit by
   extrapolation in 1/L. Control: the coefficients pi^2 / 2 and pi^2 / max(p, q), between which the constant
   was known to lie, are rejected for p != 2.
2. Size of the error: L^3 |norm - two terms| stays bounded.
3. Two-point inequality of the lower bound: D(s, t) >= 0, and the coefficient of its quadratic term.
4. Finite sums for Hilbert's matrix 1/(i + j) and for (i^2 + i j + 5 j^2)^(-1/2), with n up to e^200 (terms beyond
   200 are summed by Gauss quadrature). If M_n = M - c / ln(n)^2 + O(1 / ln(n)^3), then ((M - M_n) / c)^(-1/2) - ln n
   is bounded. Its values for ln n = 25, 50, 100, 200 settle: each step is at most 0.75 times the previous one,
   whereas a loss of a factor ln ln n would give steps of constant size.
"""
import math

import numpy as np
from scipy.signal import fftconvolve


def norm(apply, adjoint, f, p, h):
    """Norm on L_p of a positive operator, by nonlinear power iteration."""
    old = 0.0
    for step in range(100000):
        f = f / (np.sum(f**p) * h) ** (1 / p)
        g = apply(f)
        new = (np.sum(g**p) * h) ** (1 / p)
        if step % 25 == 0:
            if abs(new - old) < 1e-13:
                break
            old = new
        f = adjoint(g ** (p - 1)) ** (1 / (p - 1))
    return new


def convolution_norm(k, p, L, h):
    n = round(L / h)
    x = (np.arange(n) + 0.5) * h
    ker = k(np.arange(-n + 1, n) * h) * h
    clip = lambda v: np.maximum(v[n - 1 : 2 * n - 1], 1e-300)
    start = np.sin(math.pi * x / L) ** (2 / p) + 1e-6
    return norm(lambda f: clip(fftconvolve(f, ker)), lambda g: clip(fftconvolve(g, ker[::-1])), start, p, h)


kernels = {
    "gaussian": lambda u, q: np.exp(-u * u / 2),
    "one-sided": lambda u, q: np.where(u > 0, np.exp(-np.abs(u)), 0.5 * (u == 0)) + 0.3 * np.exp(-2 * (u + 2) ** 2),
    "two blocks": lambda u, q: 1.0 * (np.abs(u - 1) < 0.5) + 1.0 * (np.abs(u + 3) < 0.25),
    "Hilbert": lambda u, q: 1 / (np.exp(u / q) + np.exp(-u * (1 - 1 / q))),
}
for name, kernel in kernels.items():
    h, lengths = (0.2, (200, 400, 800)) if name == "Hilbert" else (0.05, (40, 80, 160))
    for p in (1.4, 3.0, 5.0):
        q = p / (p - 1)
        k = lambda u: kernel(u, q)
        u = np.arange(-1200, 1201) * h
        w = k(u) * h
        mass = w.sum()
        spread = (w * u**2).sum() - (w * u).sum() ** 2 / mass
        if name == "Hilbert":
            assert abs(mass * math.sin(math.pi / p) / math.pi - 1) < 1e-6 and abs(spread / mass**3 - 1) < 1e-5
        c = 2 * math.pi**2 * spread / (p * q)
        gaps = [mass - convolution_norm(k, p, L, h) for L in lengths]
        r = [L**2 * g / c for L, g in zip(lengths, gaps)]
        limit = 2 * r[2] - r[1]
        cubic = [L**3 * abs(g - c / L**2) / c for L, g in zip(lengths, gaps)]
        assert abs(limit - 1) < 4e-3, limit
        assert abs(limit - p * q / 4) > 0.02 and abs(limit - min(p, q) / 2) > 0.02
        assert cubic[2] < 1.2 * cubic[1] and cubic[1] < 1.2 * cubic[0]
        print(f"{name}, p = {p}: limit / prediction {limit:.4f}; bounds of 1976 {min(p, q) / 2:.3f} to {p * q / 4:.3f}; "
              f"L^3 error {cubic[0]:.2f}, {cubic[1]:.2f}, {cubic[2]:.2f}")

rng = np.random.default_rng(0)
s, t = rng.random((2, 10**6))
for p in (1.2, 3.0, 7.0):
    q = p / (p - 1)
    D = lambda s, t: s**2 / q + t**2 / p - s ** (2 / q) * t ** (2 / p)
    assert D(s, t).min() > -1e-12
    e = 1e-3
    assert abs((D(1 + e, 1) + D(1, 1 + e)) / 2 / e**2 * p * q / 2 - 1) < 1e-2
print("two-point inequality: nonnegative, with quadratic coefficient 2 / (p q)")


def nodes(length, exact=200):
    """Nodes and weights for the sum over 1 <= j <= exp(length)."""
    j = np.arange(1, exact + 1.0)
    start = math.log(exact + 0.5)
    panels = math.ceil(length - start)
    step = (length - start) / panels
    g, w = np.polynomial.legendre.leggauss(6)
    x = np.exp(start + step * (np.arange(panels)[:, None] + (g + 1) / 2)).ravel()
    return np.r_[j, x], np.r_[np.ones(exact), np.tile(w * step / 2, panels) * x]


u = np.arange(-6000, 6001) * 0.02
profiles = {"Hilbert": lambda t: 1 / (1 + t), "not symmetric": lambda t: 1 / np.sqrt(1 + t + 5 * t * t)}
for name, profile in profiles.items():
    for p in (1.5, 2.0, 4.0):
        q = p / (p - 1)
        # with t = e^u, t^(-1/p) dt = e^(u/q) du
        M, delta, gamma = (np.sum(profile(np.exp(u)) * np.exp(u / q) * u**j) * 0.02 for j in range(3))
        if name == "Hilbert":
            assert abs(M * math.sin(math.pi / p) / math.pi - 1) < 1e-9
        c = 2 * math.pi**2 / (p * q) * (gamma - delta**2 / M)
        excess = []
        for length in (25, 50, 100, 200):
            x, w = nodes(length)
            A = profile(x / x[:, None]) / x[:, None]
            f = x ** (-1 / p) * np.sin(math.pi * (np.log(x) + 3) / (length + 6)) ** (2 / p)
            old = 0.0
            for step in range(20001):
                f = f / (w @ f**p) ** (1 / p)
                g = A @ (w * f)
                if step % 50 == 0:
                    new = (w @ g**p) ** (1 / p)
                    if abs(new - old) < 1e-14:
                        break
                    old = new
                f = (A.T @ (w * g ** (p - 1))) ** (1 / (p - 1))
            assert step < 20000
            excess.append(((M - new) / c) ** -0.5 - length)
        steps = np.abs(np.diff(excess))
        assert steps[1] < 0.75 * steps[0] and steps[2] < 0.75 * steps[1]
        print(f"sums, {name}, p = {p}: " + ", ".join(f"{e:.3f}" for e in excess))
print("All checks passed")
