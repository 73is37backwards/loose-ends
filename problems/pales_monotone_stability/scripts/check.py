"""Numerical checks of the finite block (they are not part of the proof).

Usage: python3 check.py        (a few seconds; needs numpy)

1. Lemma 4 on a grid of ratios b/a.
2. Lemma 5: the inequality F(z) >= F(x) + <P(x), z - x> - 2|z - x| and P(x_k) = v_k, at random points
   on several scales.  Control: without the drift in the normal direction the inequality fails.
3. Lemma 6: the sum over consecutive points is at most 1/4 - (log N)/2.
4. Lemma 8: for two blocks along a line, the glued maximum is attained by the block of the point.
"""
import numpy as np

rng = np.random.default_rng(20261223)


def block(n, s=1.0, y=(0.0, 0.0), drift=1.0):
    k = np.arange(1, n + 1.0)
    beta = 1 / n**2
    x = np.asarray(y) + s * np.c_[k, beta * k**2]
    v = -np.c_[np.log(k) + 0.5, drift / (4 * beta * k)]
    return x, v, -s * k * np.log(k)


def cones(z, x, v, f):
    d = z[:, None] - x
    return f + (d * v).sum(-1) - 2 * np.linalg.norm(d, axis=-1)


def worst(z, x, v, f):
    """Smallest value of (F(z) - F(x) - <P(x), z - x>) / |z - x| over pairs of points of z."""
    phi = cones(z, x, v, f)
    i = phi.argmax(1)
    big, p = phi[np.arange(len(z)), i], v[i]
    d = z - z[:, None]
    r = np.linalg.norm(d, axis=-1)
    q = big - big[:, None] - (p[:, None] * d).sum(-1)
    return (q[r > 1e-9] / r[r > 1e-9]).min(), i


u = np.exp(np.linspace(-20, 20, 400001))
assert (u * np.log(u) - (u - 1) <= (u - 1) ** 2 / 4 + 2 * abs(u - 1) + 1e-12).all()
print("Lemma 4: ok")

for n in (2, 9, 60, 300):
    x, v, f = block(n)
    z = np.r_[x, x[rng.integers(0, n, 1500)] + rng.normal(size=(1500, 2)) * 10 ** rng.uniform(-5, 2, (1500, 1))]
    low, i = worst(z, x, v, f)
    assert low >= -2 - 1e-6 and (i[:n] == np.arange(n)).all()
    total = ((v[1:] - v[:-1]) * (x[1:] - x[:-1])).sum()
    assert total <= 0.25 - 0.5 * np.log(n) + 1e-9
    print(f"N={n}: smallest quotient {low:.3f} >= -2, chain sum {total:.3f} <= {0.25 - 0.5 * np.log(n):.3f}")

x, v, f = block(60, drift=0.0)
low = (f - f[:, None] - (v[:, None] * (x - x[:, None])).sum(-1) + 2 * np.linalg.norm(x - x[:, None], axis=-1)).min()
assert low < -1
print(f"control without drift: violation {low:.3f}")

one, two = block(9), block(27, s=0.5, y=(100.0, 3.0))
z = np.r_[one[0], two[0]]
a, b = cones(z, *one).max(1), cones(z, *two).max(1)
gap = np.abs(a - b).max()
b = b + gap / 20 * (z[:, 0] - 55)
assert (a[:9] >= b[:9]).all() and (b[9:] >= a[9:]).all()
print("gluing: ok")
print("all checks passed")
