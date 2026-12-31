"""python3 surface.py folder: surface.webp, three heights in one picture: hammered enamel, crackle paint, and the stains of old brass."""
import sys, numpy as np
from pathlib import Path
from PIL import Image
OUT = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).parent.parent / 'assets/thread'; rng = np.random.default_rng(124)
def noise(h, w, fy, fx, oct=5, gain=.5):
    """soft noise that repeats, with fy by fx hills"""
    out = np.zeros((h, w), np.float32); amp = 1; tot = 0; Y, X = np.mgrid[0:h, 0:w].astype(np.float32)
    for _ in range(oct):
        g = rng.standard_normal((fy, fx)).astype(np.float32); y = Y / h * fy; x = X / w * fx; iy = y.astype(int); ix = x.astype(int); s = lambda t: t * t * t * (t * (6 * t - 15) + 10); ty, tx = s(y - iy), s(x - ix); a = g[iy % fy, ix % fx]; b = g[iy % fy, (ix + 1) % fx]; c = g[(iy + 1) % fy, ix % fx]; d = g[(iy + 1) % fy, (ix + 1) % fx]
        out += amp * ((a * (1 - tx) + b * tx) * (1 - ty) + (c * (1 - tx) + d * tx) * ty); tot += amp * amp; amp *= gain; fy *= 2; fx *= 2
        if fy > h // 2 or fx > w // 2: break
    return out / tot ** .5
def step(a, b, x): t = np.clip((x - a) / (b - a), 0, 1); return t * t * (3 - 2 * t)
# a board cut a little off the middle of the trunk: the rings of the year become long arches
h, w = 1024, 4096; Y, X = np.mgrid[0:h, 0:w].astype(np.float32); v = Y / h; u = X / w
cy = .46 + .10 * noise(h, w, 1, 3, 2) * .6; depth = .10 + .09 * np.sin(u * 2 * np.pi + .7) + .05 * np.sin(u * 4 * np.pi + 2.1); r = np.sqrt((v - cy) ** 2 + depth ** 2) + .020 * noise(h, w, 4, 6, 4) + .0045 * noise(h, w, 24, 8, 3)
k = r * 23; t = k - np.floor(k); late = step(.45, .93, t) * (1 - step(.95, 1, t)); year = np.interp(np.floor(k) % 41, np.arange(41), rng.uniform(.55, 1, 41)); ring = late * year
fibre = noise(h, w, 256, 12, 2); streak = noise(h, w, 20, 3, 4); cloud = noise(h, w, 3, 5, 4); pore = step(1.25, 2.1, noise(h, w, 380, 60, 1)) * (.45 + .55 * step(.2, .8, 1 - t)); flame = noise(h, w, 2, 40, 2) * .5
tone = .50 - .34 * ring + .055 * fibre + .085 * streak + .07 * cloud + .035 * flame; tone = np.clip(tone, 0, 1)
stops = np.array([0, .18, .38, .58, .8, 1]); cols = np.array([(.020, .008, .004), (.050, .019, .008), (.125, .050, .019), (.235, .100, .038), (.36, .170, .068), (.47, .24, .105)]); lin = np.stack([np.interp(tone, stops, cols[:, i]) for i in range(3)], -1); lin *= (1 - .72 * pore)[..., None]; lin[..., 0] *= 1 + .05 * cloud
srgb = np.where(lin < .0031308, lin * 12.92, 1.055 * np.clip(lin, 1e-6, 1) ** (1 / 2.4) - .055);
n = 512
def cells(k, jit=.95):
    g = (np.mgrid[0:k, 0:k].transpose(1, 2, 0) + .5 + jit * (rng.random((k, k, 2)) - .5)).astype(np.float32); Y, X = np.mgrid[0:n, 0:n].astype(np.float32) / n * k; best = np.full((n, n), 9., np.float32); sec = best.copy()
    for dy in (-1, 0, 1):
        for dx in (-1, 0, 1):
            iy, ix = np.floor(Y).astype(int) + dy, np.floor(X).astype(int) + dx; p = g[iy % k, ix % k] + np.stack([iy - iy % k, ix - ix % k], -1); d = np.hypot(p[..., 0] - Y, p[..., 1] - X); sec = np.where(d < best, best, np.minimum(sec, d)); best = np.minimum(best, d)
    return best, sec
nrm = lambda a: (a - a.min()) / (a.max() - a.min()); a, b = cells(26); hammer = nrm(step(0, .55, b - a) * .7 + .12 * noise(n, n, 6, 6, 3)); a, b = cells(64); crackle = nrm(step(0, .5, b - a) * .8 + .16 * noise(n, n, 48, 48, 2)); stain = nrm(noise(n, n, 5, 5, 6, .62))
Image.fromarray((np.stack([hammer, crackle, stain], -1) * 255 + .5).astype(np.uint8)).save(OUT / "surface.webp", quality=78, method=6)
