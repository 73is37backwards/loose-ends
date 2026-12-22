"""Numerical checks for the Komornik-Loreti inequality (they are not part of the proof).

Usage: python3 check.py        (a few seconds; needs numpy)

1. Total positivity: minors of cos_+^q (x - l) are nonnegative when each open interval of length pi
   contains at most floor(q) + 2 nodes.  Control: negative minors appear with one node more.
2. The inequality int G'^2 <= M^2 int G^2 on random admissible nodes, through the smallest
   eigenvalue of the matrix of Lemma 4.1 of the source.
3. Sharpness: the ratio tends to M^2 for the periodic nodes of the paper.
4. Necessity of the gap condition: with M + 1 nodes in a short interval the ratio is unbounded.
"""
import numpy as np

rng = np.random.default_rng(20261223)
HALF = np.pi / 2
GX, GW = np.polynomial.legendre.leggauss(24)


def kernel(q, t):
    return np.where(np.abs(t) < HALF, np.abs(np.cos(t)) ** q, 0.0)


def dkernel(m, t):
    return np.where(np.abs(t) < HALF, -m * np.cos(t) ** (m - 1) * np.sin(t), 0.0)


def rule(nodes):
    """Gauss rule on the intervals between the end points of all supports."""
    pts = np.unique(np.concatenate([nodes - HALF, nodes + HALF]))
    a, h = pts[:-1], np.diff(pts)
    cuts = [np.linspace(p, p + d, 1 + int(np.ceil(d))) for p, d in zip(a, h)]
    lo = np.concatenate([c[:-1] for c in cuts])
    d = np.concatenate([np.diff(c) for c in cuts])
    return (lo[:, None] + d[:, None] * (GX + 1) / 2).ravel(), (d[:, None] * GW / 2).ravel()


def admissible(n, per, rng):
    """n increasing nodes with node[k + per] - node[k] >= pi, often with equality."""
    out = [0.0]
    for k in range(1, n):
        x = out[-1] + rng.exponential(0.6) * rng.choice([0.2, 1.0]) + 1e-3
        if k >= per:
            x = max(x, out[k - per] + np.pi)
        out.append(x)
    return np.array(out)


def min_minor(q, per, trials):
    """Smallest determinant, relative to the product of the row norms, for orders up to per + 4."""
    worst = 0.0
    for _ in range(trials):
        r = int(rng.integers(2, per + 5))
        l = admissible(r, per, rng)
        x = np.sort(l + rng.uniform(-HALF, HALF, r))
        a = kernel(q, x[:, None] - l[None, :])
        s = np.linalg.norm(a, axis=1)
        if s.min() > 0:
            worst = min(worst, np.linalg.det(a / s[:, None]))
    return worst


def forms(m, nodes):
    x, w = rule(nodes)
    h = kernel(m, x[:, None] - nodes[None, :])
    d = dkernel(m, x[:, None] - nodes[None, :])
    return h.T @ (w[:, None] * h), d.T @ (w[:, None] * d), x, w, h


print("1. smallest relative minor, admissible nodes / control with one node more")
for q in (0, 0.4, 1, 1.5, 2, 2.7, 3, 4):
    top = int(q) + 2
    good, bad = min_minor(q, top, 15000), min_minor(q, top + 1, 15000)
    print(f"   q={q}: {good:.1e}   {bad:.1e}")
    assert good > -1e-12 and bad < -1e-9

print("2. smallest eigenvalue of the matrix; error in Lemma 4.1")
for m in range(2, 7):
    low, err = np.inf, 0.0
    for _ in range(300):
        nodes = admissible(int(rng.integers(2, 12)), m, rng)
        g, d, x, w, h = forms(m, nodes)
        a = h.T @ (w[:, None] * kernel(m - 2, x[:, None] - nodes[None, :]))
        low = min(low, np.linalg.eigvalsh((a + a.T) / 2)[0])
        err = max(err, np.abs(m * m * g - d - m * (m - 1) * a).max())
    print(f"   M={m}: {low:.1e}   {err:.1e}")
    assert low > -1e-12 and err < 1e-11

print("3. ratio / M^2 for periodic nodes and R = 5, 20, 80 (sharpness)")
for m in range(2, 6):
    s = np.pi * (np.arange(m) + rng.uniform(0, 0.3, m)) / m
    t = np.linspace(0, 2 * np.pi, 400, endpoint=False)
    v = np.cos(t[:, None] + s[None, :]) ** m
    e = np.stack([np.cos(m * t), np.sin(m * t)], axis=1)
    c = np.linalg.svd(np.hstack([v, -e]))[2][-1][:m]
    row = []
    for big in (5, 20, 80):
        j = np.arange(-big, big + 1)
        nodes = -(s[None, :] + np.pi * j[:, None])
        coef = (((-1.0) ** (j * m))[:, None] * c[None, :]).ravel()
        g, d, *_ = forms(m, nodes.ravel())
        row.append(coef @ d @ coef / (coef @ g @ coef) / m ** 2)
    print(f"   M={m}: " + "  ".join(f"{r:.5f}" for r in row))
    assert max(row) <= 1 + 1e-9 and row[-1] > 0.95 and row[0] < row[-1]

print("4. ratio / M^2 for M + 1 nodes with spacing 0.2, 0.1, 0.05 (control)")
for m in range(2, 5):
    row = []
    for step in (0.2, 0.1, 0.05):
        nodes = step * np.arange(m + 1)
        c = np.array([1.0])
        for _ in range(m):
            c = np.convolve(c, [1.0, -1.0])
        g, d, *_ = forms(m, nodes)
        row.append(c @ d @ c / (c @ g @ c) / m ** 2)
    print(f"   M={m}: " + "  ".join(f"{r:.3f}" for r in row))
    assert row[0] < row[1] < row[2] and row[2] > 1
print("all checks passed")
