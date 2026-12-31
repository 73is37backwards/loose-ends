"""Small tools to make shapes from numbers: every surface is a grid of points, with normals weighted by area so that a rounded edge shades as one."""
import numpy as np
TAU = 2 * np.pi
class Model:
    def __init__(s): s.parts = {}
    def add(s, part, *pieces, at=None):
        for p in pieces:
            for q in (p if isinstance(p, list) else [p]):
                V, N, U, F, m = q
                if at is not None: V = V @ at[:3, :3].T + at[:3, 3]; N = N @ at[:3, :3].T
                s.parts.setdefault(part, []).append((V, N, U, F, m))
def T(x=0, y=0, z=0): M = np.eye(4); M[:3, 3] = x, y, z; return M
def R(ax, a): c, s = np.cos(a), np.sin(a); M = np.eye(4); i, j = {'x': (1, 2), 'y': (2, 0), 'z': (0, 1)}[ax]; M[i, i] = c; M[i, j] = -s; M[j, i] = s; M[j, j] = c; return M
def turn(a): return R('z', -a * TAU)
def grid(P, mat, uv=None, wrap=False, flip=False, wrapm=False):
    """P is m by n by 3; with wrap the last column repeats the first"""
    P = np.asarray(P, float); m, n = P.shape[:2]; d1 = P[1:, 1:] - P[:-1, :-1]; d2 = P[1:, :-1] - P[:-1, 1:]; A = np.cross(d1, d2); A = -A if flip else A
    N = np.zeros_like(P); N[:-1, :-1] += A; N[1:, :-1] += A; N[:-1, 1:] += A; N[1:, 1:] += A
    if wrap: s = N[:, 0] + N[:, -1]; N[:, 0] = s; N[:, -1] = s
    if wrapm: s = N[0] + N[-1]; N[0] = s; N[-1] = s
    for i in (0, m - 1):
        if np.ptp(P[i], axis=0).max() < 1e-7: N[i] = N[i].sum(0)
    N /= np.maximum(np.linalg.norm(N, axis=-1, keepdims=True), 1e-12)
    i = np.arange(m * n).reshape(m, n); a, b, c, d = i[:-1, :-1].ravel(), i[:-1, 1:].ravel(), i[1:, 1:].ravel(), i[1:, :-1].ravel()
    F = np.concatenate([np.stack([a, c, d] if not flip else [a, d, c], 1), np.stack([a, b, c] if not flip else [a, c, b], 1)])[:, ::1]
    # a quad that has lost a side leaves one triangle
    V = P.reshape(-1, 3); ar = np.linalg.norm(np.cross(V[F[:, 1]] - V[F[:, 0]], V[F[:, 2]] - V[F[:, 0]]), axis=1); F = F[ar > 1e-10]
    g = np.cross(V[F[:, 1]] - V[F[:, 0]], V[F[:, 2]] - V[F[:, 0]]); NN = N.reshape(-1, 3)
    if len(F) and (g * NN[F[:, 0]]).sum() < 0: F = F[:, ::-1]
    if uv is None: uv = np.stack(np.broadcast_arrays(np.linspace(0, 1, n)[None], np.linspace(0, 1, m)[:, None]), -1)
    return V, NN, np.asarray(uv, float).reshape(-1, 2), F, mat
def face(q, good):
    """turn a surface over when it looks the wrong way"""
    V, N, U, F, m = q; return q if good >= 0 else (V, -N, U, F[:, ::-1], m)
def inside(q):
    V, N, U, F, m = q; a, b, c = V[F[:, 0]], V[F[:, 1]], V[F[:, 2]]; o = V.mean(0); return ((a - o) * np.cross(b - o, c - o)).sum()
def fillet(pts, k=4):
    """a broken line given by corners (x, y, radius) with each corner rounded; long straight runs keep both ends"""
    out = []; L = [tuple(p) + (0,) * (3 - len(p)) for p in pts]
    for i, (x, y, r) in enumerate(L):
        p = np.array([x, y], float)
        if r <= 0 or i in (0, len(L) - 1): out.append(p); continue
        a, b = np.array(L[i - 1][:2]) - p, np.array(L[i + 1][:2]) - p; la, lb = np.hypot(*a), np.hypot(*b); a /= la; b /= lb; half = np.arccos(np.clip(a @ b, -1, 1)) / 2
        if half > np.pi / 2 - .02: out.append(p); continue
        t = min(r / np.tan(half), la * .5, lb * .5); rr = t * np.tan(half); c = p + (a + b) / np.linalg.norm(a + b) * rr / np.sin(half); s, e = p + a * t - c, p + b * t - c; w = np.arccos(np.clip(s @ e / rr / rr, -1, 1))
        for q in range(k + 1): u = q / k; out.append(c + (np.sin((1 - u) * w) * s + np.sin(u * w) * e) / max(np.sin(w), 1e-9))
    return np.array(out)
FLAW = .0005
def lathe(pts, mat, n=64, k=4, arc=(0, 1), uv=(1, 1), grain=False, wave=None):
    """a profile of (r, z, rounding) turned about z, outside to the left as one goes. arc in turns, clockwise from +y. No finer than the eye can tell: a chord never leaves the round by more than FLAW"""
    if wave is None: n = min(n, int(np.ceil(np.pi * np.sqrt(max(q[0] for q in pts) / (2 * FLAW)) * abs(arc[1] - arc[0]) / 4)) * 4); f = max([q[2] for q in pts if len(q) > 2] or [0]); k = min(k, max(2, int(np.ceil(np.pi / 4 / np.arccos(max(0, 1 - FLAW / max(f, 1e-6)))))))
    p = fillet(pts, k); a = np.linspace(arc[0], arc[1], n + 1) * TAU; r = p[:, :1] * np.ones_like(a); z = p[:, 1:] * np.ones_like(a)
    if wave is not None: r = r + wave(a[None], p[:, 1:2], p[:, :1])
    P = np.stack([r * np.sin(a), r * np.cos(a), z], -1); l = np.concatenate([[0], np.cumsum(np.hypot(*np.diff(p, axis=0).T))])
    full = p[:, 0].max() * TAU; u = np.stack(np.broadcast_arrays((a / TAU * 4 * max(1, round(full / 4)))[None], l[:, None]), -1) if grain else np.stack(np.broadcast_arrays((a / TAU * uv[0])[None], (l * uv[1])[:, None]), -1)
    q = grid(P, mat, u, wrap=abs(arc[1] - arc[0] - 1) < 1e-9); ax = [] if p[:, 0].min() > .75 * p[:, 0].max() else [(0, p[-1, 1]), (0, p[0, 1])]; A = np.array([*p, *ax, p[0]]); area = (A[:-1, 0] * A[1:, 1] - A[1:, 0] * A[:-1, 1]).sum() / 2; d = np.diff(p, axis=0); w = np.hypot(*d.T); rad = np.stack([np.sin(a), np.cos(a), 0 * a], 1)
    if abs(area) < 1e-6: return face(q, q[1][:, 2].mean())
    # the outside is to the right of a path that goes round anticlockwise
    i = int(np.argmax(w)); m_ = (p[i] + p[i + 1]) / 2; n2 = np.array([d[i, 1], -d[i, 0]]) * np.sign(area); j = 0 if n + 1 > 0 else 0; P0 = q[1].reshape(len(p), n + 1, 3); mean = (P0[i, j] + P0[i + 1, j]) / 2; return face(q, mean[:2] @ rad[j, :2] * n2[0] + mean[2] * n2[1])
def frames(C, up=(0, 0, 1)):
    C = np.asarray(C, float); D = np.gradient(C, axis=0); D /= np.linalg.norm(D, axis=1, keepdims=True); A = np.cross(D, up); A /= np.maximum(np.linalg.norm(A, axis=1, keepdims=True), 1e-9); B = np.cross(A, D); return D, A, B
def sweep(C, rad, mat, n=12, up=(0, 0, 1), sec=None, closed=False, caps=True, uvs=1):
    """a section carried along a line. rad may change on the way; sec is a loop (n, 2) in place of the circle"""
    C = np.asarray(C, float); rad = np.broadcast_to(np.asarray(rad, float), len(C)).copy()
    if closed: C = np.concatenate([C, C[:1]]); rad = np.append(rad, rad[0])
    if closed: D = np.roll(C[:-1], -1, 0) - np.roll(C[:-1], 1, 0); D /= np.linalg.norm(D, axis=1, keepdims=True); D = np.concatenate([D, D[:1]]); A = np.cross(D, up); A /= np.linalg.norm(A, axis=1, keepdims=True); B = np.cross(A, D)
    else:
        if caps:
            e = min(rad[0], np.linalg.norm(C[1] - C[0]) * .9); D0 = (C[1] - C[0]) / np.linalg.norm(C[1] - C[0]); D1 = (C[-1] - C[-2]) / np.linalg.norm(C[-1] - C[-2]); q = np.array([1, .92, .6, .2, 0]); s = np.sqrt(1 - q ** 2)
            C = np.concatenate([C[0] - D0 * rad[0] * q[:, None], C[1:-1], C[-1] + D1 * rad[-1] * q[::-1, None]]); rad = np.concatenate([rad[0] * s, rad[1:-1], rad[-1] * s[::-1]]); del e
        D, A, B = frames(C, up)
    a = np.linspace(0, TAU, n + 1); S = np.stack([np.cos(a), np.sin(a)], 1) if sec is None else np.concatenate([sec, sec[:1]])
    P = C[:, None] + rad[:, None, None] * (S[None, :, :1] * A[:, None] + S[None, :, 1:] * B[:, None]); l = np.concatenate([[0], np.cumsum(np.linalg.norm(np.diff(C, axis=0), axis=1))]) * uvs
    q = grid(P, mat, np.stack(np.broadcast_arrays(l[:, None], np.linspace(0, 1, P.shape[1])[None]), -1), wrap=True, wrapm=closed); return face(q, (q[1].reshape(P.shape) * (P - C[:, None])).sum())
def outline(w, h, r, k=6):
    """a rectangle with round corners, anticlockwise"""
    L = []; r = min(r, w / 2 - 1e-6, h / 2 - 1e-6)
    for cx, cy, a0 in ((w / 2 - r, h / 2 - r, 0), (-w / 2 + r, h / 2 - r, .25), (-w / 2 + r, -h / 2 + r, .5), (w / 2 - r, -h / 2 + r, .75)):
        for q in range(k + 1): a = (a0 + .25 * q / k) * TAU; L.append((cx + r * np.cos(a), cy + r * np.sin(a)))
    return np.array(L)
def plate(loop, prof, mat, cap=(True, True), k=3, uvs=1):
    """a closed loop raised along z: prof is (inset, z, rounding) from the bottom up"""
    L = np.asarray(loop, float); E = np.roll(L, -1, 0) - np.roll(L, 1, 0); E /= np.linalg.norm(E, axis=1, keepdims=True); N = np.stack([E[:, 1], -E[:, 0]], 1); p = fillet(prof, k); L = np.concatenate([L, L[:1]]); N = np.concatenate([N, N[:1]])
    P = [np.concatenate([L - N * i, np.full((len(L), 1), z)], 1) for i, z in p]; c = L[:-1].mean(0)
    mid = lambda z: np.tile([*c, z], (len(L), 1))
    if cap[0]: P = [mid(p[0, 1])] + [P[0]] + P
    if cap[1]: P = P + [P[-1]] + [mid(p[-1, 1])]
    P = np.array(P); q = grid(P, mat, P[..., :2] * uvs, wrap=True); return face(q, inside(q))
def ball(r, mat, n=24, m=12, sq=1): a = np.linspace(-np.pi / 2, np.pi / 2, m + 1); return lathe([(r * np.cos(x), r * np.sin(x) * sq) for x in a], mat, n)
def gear(r, teeth, h, t, mat, hole=0, spokes=0):
    """a toothed wheel lying flat, with spokes when asked"""
    out = []; prof = np.array([(0, -1), (.28, -1), (.42, 1), (.70, 1), (.84, -1), (.9999, -1)]); a = []; rr = []
    for i in range(teeth):
        for q, s in prof: a.append((i + q) / teeth * TAU); rr.append(r + s * h / 2)
    a, rr = np.array(a), np.array(rr); L = np.stack([rr * np.cos(a), rr * np.sin(a)], 1)
    if not spokes: return [plate(L, [(.002, -t / 2), (0, -t / 2 + .002), (0, t / 2 - .002), (.002, t / 2)], mat, k=0)]
    inner = r * .80; ring = np.stack([inner * np.cos(a), inner * np.sin(a)], 1); lo, hi = -t / 2, t / 2
    P = [np.concatenate([q, np.full((len(q), 1), z)], 1) for q, z in ((ring, lo), (L * .998, lo), (L, lo + .002), (L, hi - .002), (L * .998, hi), (ring, hi), (ring, lo))]; P = [np.concatenate([q, q[:1]]) for q in P]
    for i in range(6): out.append(grid(np.array([P[i], P[i + 1]]), mat, wrap=True))
    for i in range(spokes):
        g = np.linspace(.12, .84, 7); w = .055 * r * (1 + 1.4 * (abs(g - .48) / .36) ** 3); S = np.concatenate([np.stack([g * r, -w], 1), np.stack([g * r, w], 1)[::-1]]); out.append([plate(S, [(.0015, lo * .7), (0, lo * .7 + .002), (0, hi * .7 - .002), (.0015, hi * .7)], mat, k=0)][0]); out[-1] = tuple(x @ R('z', i / spokes * TAU)[:3, :3].T if j < 2 else x for j, x in enumerate(out[-1]))
    out.append(lathe([(0, hi * 1.5), (.13 * r, hi * 1.5, .004), (.2 * r, hi * .7), (.2 * r, lo * .7), (0, lo * .7)], mat, 24)); return out
