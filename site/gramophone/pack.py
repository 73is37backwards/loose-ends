"""python3 pack.py folder: parts.npz, and the light if it has been baked, packed for the page: machine.gz, machine.json, light.webp"""
import sys, json, numpy as np
from pathlib import Path
from PIL import Image
from small import shrink
D = Path(sys.argv[1]); HERE = Path(__file__).parent.parent / 'assets/thread'; Z = np.load(D / 'parts.npz'); B = np.load(D / 'light.npz') if (D / 'light.npz').exists() else None
names = [k[:-2] for k in Z if k.endswith('_v') and k != 'horn_v']; parts = {}; VV, II = [], []; nv = ni = 0
def order(F, n):
    """the points in the order in which the triangles call them, so that neighbours are near in the file"""
    first = np.full(n, len(F) * 3); f = F.ravel(); np.minimum.at(first, f, np.arange(len(f))); o = np.argsort(first, kind='stable'); o = o[:len(np.unique(f))]; back = np.full(n, -1); back[o] = np.arange(len(o)); return o, back[F]
def calm(F, N, L, ao):
    """the light is counted ray by ray and comes with grain. Each point listens to its neighbours that face the same way: smoother to the eye, and half the size in the file"""
    e = np.concatenate([F[:, [0, 1]], F[:, [1, 2]], F[:, [2, 0]]]); e = np.unique(np.sort(e, 1), axis=0); w = np.clip((N[e[:, 0]] * N[e[:, 1]]).sum(1), 0, 1) ** 8; q = np.column_stack([np.sqrt(np.clip(L, 0, None)), ao]); s = np.zeros(len(N)); np.add.at(s, e[:, 0], w); np.add.at(s, e[:, 1], w)
    for _ in range(3):
        m = np.zeros_like(q); np.add.at(m, e[:, 0], q[e[:, 1]] * w[:, None]); np.add.at(m, e[:, 1], q[e[:, 0]] * w[:, None]); q = q * .5 + .5 * np.where(s[:, None] > 0, m / np.maximum(s, 1e-9)[:, None], q)
    return q[:, :3] ** 2, q[:, 3]
for k in names:
    V, N, U, F, M = (Z[f'{k}_{c}'] for c in 'vnufm'); 
    F = F[np.argsort(F.min(1), kind='stable')]; o, F = order(F, len(V)); V, N, U, M = V[o], N[o], U[o], M[o]; q = np.zeros((len(V), 10), np.int16); q[:, :3] = np.round(V / 4 * 32767); n = N / np.maximum(np.abs(N).sum(1, keepdims=True), 1e-9); e = n[:, :2].copy(); low = n[:, 2] < 0; e[low] = (1 - np.abs(n[low][:, ::-1][:, 1:])) * 0 + np.stack([(1 - abs(n[low, 1])) * np.where(n[low, 0] >= 0, 1, -1), (1 - abs(n[low, 0])) * np.where(n[low, 1] >= 0, 1, -1)], 1)
    q[:, 4:6] = np.round(e * 511) * 64; q[:, 6:8] = np.round(np.clip(U / 20, -1, 1) * 32767)
    if B is not None and k + '_l' in B: L, ao = calm(F, N, B[k + '_l'][o], B[k + '_a'][o])
    else: L = np.full((len(V), 3), .25); ao = np.ones(len(V))
    b = np.zeros((len(V), 4), np.uint8); b[:, 0] = M; b[:, 1] = np.round(np.clip(ao, 0, 1) * 63) * 4; q[:, 3] = b[:, :2].copy().view(np.int16)[:, 0]; c = np.zeros((len(V), 4), np.uint8); c[:, :3] = np.round(np.sqrt(np.clip(L, 0, 1)) * 127) * 2; q[:, 8:10] = c.view(np.int16)
    parts[k] = [ni, F.size]; VV.append(q); II.append(F.ravel() + nv); nv += len(V); ni += F.size
v = np.concatenate(VV); I = np.concatenate(II).astype(np.int64)
(HERE / 'machine.gz').write_bytes(shrink(v, I)); tint = B['tint'].round(4).tolist() if B is not None else [[1, .8, .6], [1, .8, .6], [.9, .9, 1]]
(HERE / 'machine.json').write_text(json.dumps(dict(vertices=nv, indices=ni, parts=parts, tint=tint), separators=(',', ':')))
n = 512; img = np.full((2 * n, 3 * n), 128, np.uint8)
if B is not None:
    for j, k in enumerate(('deck', 'disc')):
        for t in range(3): img[j * n:(j + 1) * n, t * n:(t + 1) * n] = np.round(np.sqrt(np.clip(B['map_' + k][t], 0, 1)) * 255)
Image.fromarray(img).save(HERE / 'light.webp', quality=90, method=6)
print(nv, 'points', ni // 3, 'triangles', *(f'{f.name} {f.stat().st_size // 1024} KB' for f in HERE.iterdir() if f.suffix in ('.gz', '.webp', '.json')))
