"""python3 textures.py folder: the walnut of the machine, grown from noise. It repeats without a seam.
wood.webp: 4096 by 1024, the grain runs along x."""
import sys, numpy as np
from pathlib import Path
from PIL import Image
OUT = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).parent.parent / 'assets/thread'; R = np.random.default_rng(29)
def noise(h, w, sy, sx, seed=None):
    """soft noise with a length in each direction, that repeats"""
    r = np.random.default_rng(seed) if seed is not None else R; f = np.fft.rfft2(r.standard_normal((h, w))); y = np.fft.fftfreq(h)[:, None]; x = np.fft.rfftfreq(w)[None]; n = np.fft.irfft2(f * np.exp(-2 * np.pi ** 2 * ((y * sy) ** 2 + (x * sx) ** 2)), (h, w)); return (n - n.mean()) / n.std()
def smooth(a, b, x): t = np.clip((x - a) / (b - a), 0, 1); return t * t * (3 - 2 * t)
def save(name, img, q): Image.fromarray(np.round(np.clip(img, 0, 1) * 255).astype(np.uint8)).save(OUT / name, quality=q, method=6)
def wood():
    H, W = 1024, 4096; v = np.arange(H)[:, None] / H
    # the rings: cut a little off the quarter, so that they run almost straight and open here and there into a long flame
    wide = noise(H, 1, 90, 1)[:, :1] * .05; lay = 15 * (v + wide * np.sin(np.pi * v) ** 2) + .85 * noise(H, W, 150, 900) + .16 * noise(H, W, 34, 520) + .035 * noise(H, W, 9, 260)
    p = lay % 1; late = smooth(.18, .90, p) * (1 - smooth(.93, 1.0, p)); k = np.floor(lay).astype(int) % 64; each = np.random.default_rng(5).uniform(.45, 1, 64)[k]; fine = .5 + .5 * np.sin(lay * 2 * np.pi * 4 + 1.3 * noise(H, W, 40, 700))
    fibre = .55 * noise(H, W, 1.1, 150) + .45 * noise(H, W, 2.6, 420); curl = noise(H, W, 150, 17) * smooth(-.6, 1.2, noise(H, W, 170, 500)) + .5 * noise(H, W, 80, 60)
    pores = smooth(1.55, 2.5, noise(H, W, .85, 15)) * (.35 + .65 * (1 - late)); slow = noise(H, W, 220, 700)
    t = .56 - .27 * late * each - .035 * fine + .034 * fibre + .050 * curl + .060 * slow; t = np.clip(t, 0, 1)[..., None]
    A, B, C = (np.array(c) for c in ((.052, .021, .012), (.150, .064, .032), (.330, .168, .088))); c = np.where(t < .5, A + (B - A) * (t * 2), B + (C - B) * (t * 2 - 1)); c = c * (1 - .62 * pores[..., None]); c = c * (1 + .020 * noise(H, W, .6, 3)[..., None])
    save('wood.webp', np.sqrt(np.clip(c, 0, 1)), 72)
if __name__ == '__main__': wood(); print(*(f'{n} {(OUT / n).stat().st_size // 1024} KB' for n in ('wood.webp',)))
