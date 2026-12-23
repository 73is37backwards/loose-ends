"""Numerical checks of the finite block (they are not part of the proof).

Usage: python3 check.py        (a few seconds; needs numpy)

1. Lemma 4 on a grid of ratios b/a.
2. Lemma 5: the inequality F(z) >= F(x) + <P(x), z - x> - 2|z - x| and P(x_k) = v_k, at random points
   on several scales.  Control: without the drift in the normal direction the inequality fails.
   (The inequality for F itself holds for every maximum of cones with these slopes, so the informative
   parts are the values P(x_k) and the control.)
3. Lemma 6: the sum over consecutive points is at most 1/4 - (log N)/2.
4. Lemma 8 for two blocks: the inequality of Lemma 5 holds for the glued function, and on each ball
   the maximum is attained by the block of that ball.  The second part is the informative one.

Lemma 7 is not tested here.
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

# Two blocks in the balls of radius rho about y = (0, 0) and (8, 0), glued as in Lemma 8.
rho, ys, sizes = 2.0, [(0.0, 0.0), (8.0, 0.0)], [9, 27]
one, two = [block(n, s=rho / (n + 1), y=y) for n, y in zip(sizes, ys)]
radius = 1 + 2 * rho + 8
tau, slack = 4.0, 2.0
bound = max((abs(f) + (np.linalg.norm(v, axis=1) + 2) * (radius + np.linalg.norm(x, axis=1))).max()
            for x, v, f in (one, two))
lam = 2 * bound / slack
x = np.r_[one[0], two[0]]
v = np.r_[one[1], two[1] + [lam, 0]]
f = np.r_[one[2], two[2] + lam * (two[0][:, 0] - tau)]
ball = rng.normal(size=(600, 2))
ball *= rho * np.sqrt(rng.random((600, 1))) / np.linalg.norm(ball, axis=1, keepdims=True)
z = np.r_[ball[:300] + ys[0], ball[300:] + ys[1], rng.uniform(-6, 14, (600, 2))]
low, i = worst(z, x, v, f)
assert low >= -2 - 1e-6 and (i[:300] < 9).all() and (i[300:600] >= 9).all()
print("gluing: ok")
print("all checks passed")
