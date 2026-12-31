"""The model as few bytes. A point is guessed from the triangle next door (the fourth corner of a parallelogram), and only the miss is sent; nothing is lost. engine.js undoes it."""
import gzip, numpy as np
FOLD = ((0, 0, 1), (1, 0, 1), (2, 0, 1), (4, 6, 0), (5, 6, 0), (6, 0, 1), (7, 0, 1))  # column, empty bits below, guessed across the edge (1) or from the point before (0)
BYTES = ((6, 0, 2), (7, 2, 0), (16, 1, 1), (17, 1, 1), (18, 1, 1))                       # the same for single bytes; 2: sent as it is
def doors(T, nv):
    """for each point, in the order in which they come: the two corners it shares and the one across from it"""
    seen = bytearray(nv); edge = {}; near = np.full((nv, 3), -1, np.int64)
    for t in T.tolist():
        for k in range(3):
            v = t[k]
            if not seen[v]:
                seen[v] = 1; b, c = t[(k + 1) % 3], t[(k + 2) % 3]
                if seen[b] and seen[c]: near[v] = b, c, edge.get((min(b, c), max(b, c)), -1)
        for k in range(3): b, c = t[k], t[(k + 1) % 3]; edge[min(b, c), max(b, c)] = t[(k + 2) % 3]
    return near
def shrink(q, I):
    """q: nv by 10 numbers of two bytes; I: the corners of the triangles, each point named in the order of its first use"""
    nv = len(q); near = doors(I.reshape(-1, 3), nv); B = q.copy().view(np.uint8).reshape(nv, 20); one, two = near[:, 0] >= 0, near[:, 2] >= 0; out = []
    def miss(x, across):
        x = x.astype(np.int64); g = np.concatenate([[0], x[:-1]])
        if across: g[one] = (x[near[one, 0]] + x[near[one, 1]]) >> 1; g[two] = x[near[two, 0]] + x[near[two, 1]] - x[near[two, 2]]
        return x - g
    top = np.maximum.accumulate(np.concatenate([[-1], I[:-1]])) + 1 - I; assert top.min() >= 0; out += [(top >> 8 * k & 255).astype(np.uint8) for k in range(3)]
    for c, bits, across in FOLD: d = miss(q[:, c] >> bits, across).astype(np.int16); z = ((d << 1) ^ (d >> 15)).astype(np.uint16); out += [(z & 255).astype(np.uint8), (z >> 8).astype(np.uint8)]
    for c, bits, how in BYTES: x = B[:, c] >> bits; d = x.astype(np.int8) if how == 2 else miss(x, how).astype(np.int8); out.append(d.view(np.uint8) if how == 2 else ((d << 1) ^ (d >> 7)).astype(np.uint8))
    return gzip.compress(b''.join(a.tobytes() for a in out), 9, mtime=0)
