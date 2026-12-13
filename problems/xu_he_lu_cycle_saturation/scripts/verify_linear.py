#!/usr/bin/env python3
"""Check all missing-edge witnesses in examples from the flower-snark construction.

Usage: python3 verify_linear.py
       python3 verify_linear.py 40 42 43  # ell, m, n

Python standard library only.  The search for Hamilton paths and cycles is
confined to the small skeleton H.  For the full host, this checks every
constructed saturation path and the hypotheses of the cut argument, not
an exhaustive cycle search on the large graph. Run without -O.
"""
from collections import Counter
from functools import lru_cache
from itertools import combinations, product
import sys

if not __debug__:
    raise RuntimeError("The verifier requires assertions; do not use -O.")


def flower(t):
    """Vertex 4*i+s is a_i,b_i,c_i,d_i for s=0,1,2,3."""
    assert t >= 5 and t % 2 == 1
    H = [set() for _ in range(4*t)]

    def edge(u, v):
        H[u].add(v)
        H[v].add(u)

    for i in range(t):
        v, w = 4*i, 4*((i+1) % t)
        for s in (0, 2, 3):
            edge(v+1, v+s)
        edge(v, w)
        edge(v+2, w+3)
        edge(v+3, w+2)
    assert all(len(N) == 3 for N in H)
    assert all(not (N & H[w]) for N in H for w in N)
    return H


@lru_cache(None)
def skeleton(t):
    """Compute actual certificates in H; rule out a Hamilton cycle in H
    by exhaustive search for a Hamilton path joining 0 to a neighbor.
    """
    H = flower(t)
    h = len(H)
    full = (1 << h) - 1
    masks = [sum(1 << u for u in N) for N in H]

    def search(start, end, vertices):
        @lru_cache(None)
        def dfs(u, left):
            if u == end:
                return (u,) if not left else None
            options = masks[u] & left
            if left != (1 << end):
                options &= ~(1 << end)
            while options:
                bit = options & -options
                options ^= bit
                tail = dfs(bit.bit_length()-1, left ^ bit)
                if tail:
                    return (u,) + tail
            return None

        ans = dfs(start, vertices ^ (1 << start))
        dfs.cache_clear()
        if ans:
            assert ans[0] == start and ans[-1] == end
            assert len(ans) == len(set(ans)) == vertices.bit_count()
            assert all((vertices >> v) & 1 for v in ans)
            assert all(b in H[a] for a, b in zip(ans, ans[1:]))
        return ans

    for u in sorted(H[0]):
        assert search(0, u, full) is None
    paths = {}
    for u, v in combinations(range(h), 2):
        if v not in H[u]:
            path = search(u, v, full)
            assert path
            paths[u, v] = path
            paths[v, u] = path[::-1]
    cycles = {}
    for skip in range(h):
        p = min(H[skip])
        for end in sorted(H[p] - {skip}):
            path = search(p, end, full ^ (1 << skip))
            if path:
                cycles[skip] = path
                break
        assert skip in cycles and cycles[skip][0] in H[cycles[skip][-1]]
    return H, paths, cycles


def verify(ell, m, n):
    assert ell >= 40 and min(m, n) >= ell + 1
    t = ell // 8
    t -= 1 - t % 2
    H, paths, cycles = skeleton(t)
    h = len(H)
    r = ell - 2*h
    assert 0 <= r <= 15
    cells = range(h)
    # Choose nonadjacent b_0 and b_1; reserve one ordinary neighbor each.
    i, j = 1, 5
    assert j not in H[i]
    reserve = {i, j, min(H[i]), min(H[j])}
    expanded = set(sorted(set(cells) - reserve)[:r])
    d = [2 + (v in expanded) for v in cells]
    assert sum(d) == ell

    # Vertices: (cell index, bipartition side, local index).
    # Leaf cell index is -1. Local index 0 marks a port in a genuine cell.
    x, y = (i, 1, 2), (j, 0, 2)
    extra = {i: x, j: y}
    vertices = {(v, s, a) for v in cells for s in (0, 1)
                for a in range(d[v])} | {x, y}
    leaves = {(-1, s, a) for s, size in enumerate((m, n))
              for a in range(size-ell-1)}
    vertices |= leaves
    A, B = [sorted(v for v in vertices if v[1] == s) for s in (0, 1)]
    assert (len(A), len(B)) == (m, n)

    # Build edges without using any witness code.
    edges = set()
    for a, b in product(A, B):
        if a in leaves or b in leaves:
            if (a in leaves and b == x) or (b in leaves and a == y):
                edges.add((a, b))
        elif a[0] == b[0] or (a[2] == b[2] == 0 and b[0] in H[a[0]]):
            edges.add((a, b))
    assert len(edges) == m+n+3*h+3*r+2

    def alternate(v, start, end, omitted):
        """Span the vertices of cell v outside omitted, between these ends."""
        W = [(v, s, a) for s in (0, 1) for a in range(d[v])]
        if v in extra:
            W.append(extra[v])
        W = [w for w in W if w not in omitted]
        assert start in W and end in W and start != end
        W.remove(start)
        W.remove(end)
        sequence = [start]
        while W:
            w = next(w for w in W if w[1] != sequence[-1][1])
            W.remove(w)
            sequence.append(w)
        assert end[1] != sequence[-1][1]
        return sequence + [end]

    def port(v, side):
        return (v, side, 0)

    def follow(order, side, omitted, last=None):
        out = []
        for v in order:
            end = last if last is not None and v == order[-1] else port(v, 1-side)
            out.extend(alternate(v, port(v, side), end, omitted))
        return out

    def split(c, k, w, side, initial, omitted):
        # The initial segment ends at the side-port in c, leaving the
        # opposite port for a second visit at position s of the base path.
        z = min(H[c] - {k})
        order = paths[z, k]
        s = order.index(c)
        assert 0 < s < h-1
        return (initial + follow(order[:s], 1-side, omitted)
                + [port(c, 1-side)] + follow(order[s+1:], side, omitted, w))

    def shortened_cell(exclude):
        v = next(v for v in cells if d[v] == 2 and v not in exclude)
        return {(v, 0, 1), (v, 1, 1)}

    def nonleaf(u, w):
        omitted = {next((c, s, a) for a in (2, 1) if (c, s, a) not in (u, w))
                   for c, s, _ in (x, y)}
        assert u[0] != w[0]
        if w[0] not in H[u[0]]:
            initial = alternate(u[0], u, port(u[0], 1), omitted)
            return "far", initial + follow(paths[u[0], w[0]][1:], 0, omitted, w)
        if not u[2]:
            u, w = w, u
        assert u[2]
        c, side, _ = u
        initial = alternate(c, u, port(c, side), omitted | {port(c, 1-side)})
        return "near", split(c, w[0], w, side, initial, omitted)

    def one_leaf(leaf, w):
        root, other = (x, y) if leaf[1] == 0 else (y, x)
        c, side, _ = root
        k = w[0]
        assert root != w and side == w[1]
        if k != c:
            omitted = {other} | shortened_cell({i, j, k})
            if k not in H[c]:
                initial = alternate(c, root, port(c, side), omitted)
                return "leaf_far", [leaf] + initial + follow(
                    paths[c, k][1:], 1-side, omitted, w)
            initial = alternate(c, root, port(c, 1-side),
                                omitted | {port(c, side)})
            return "leaf_near", [leaf] + split(c, k, w, 1-side, initial, omitted)
        p, *order = cycles[c]
        assert d[p] == 2 and p not in (i, j) and p in H[c]
        omitted = {other, (p, 0, 1), (p, 1, 1)}
        Q = [port(p, 1-side)] + follow(order, side, omitted) + [port(p, side)]
        a, b = port(c, 1-side), port(c, side)
        a1, b1 = (c, 1-side, 1), (c, side, 1)
        if w == b:
            return "leaf_home_port", [leaf, root, a1, b1, a] + Q[::-1] + [b]
        assert w == b1
        return "leaf_home_other", [leaf, root, a1, b] + Q + [a, b1]

    def witness(a, b):
        if a in leaves and b in leaves:
            omitted = {(i, 1, 1), (j, 0, 1)} | shortened_cell({i, j})
            initial = alternate(i, x, port(i, 0), omitted)
            return "leaves", [a] + initial + follow(paths[i, j][1:], 1, omitted, y) + [b]
        if a in leaves:
            return one_leaf(a, b)
        if b in leaves:
            return one_leaf(b, a)
        return nonleaf(a, b)

    count = Counter()
    for a, b in product(A, B):
        if (a, b) in edges:
            continue
        category, P = witness(a, b)
        assert {P[0], P[-1]} == {a, b}, (a, b, category)
        assert len(P) == len(set(P)) == 2*ell, (a, b, category)
        assert set(P) <= vertices
        assert all((u, v) in edges or (v, u) in edges
                   for u, v in zip(P, P[1:])), (a, b, category)
        count[category] += 1
    total = sum(count.values())
    assert total == m*n - len(edges)
    print(f"ell={ell} m={m} n={n} J_{t}: {len(edges)} edges; "
          f"{total} missing edges checked; {dict(sorted(count.items()))}")


if __name__ == "__main__":
    if len(sys.argv) == 4:
        verify(*map(int, sys.argv[1:]))
    elif len(sys.argv) == 1:
        for case in [(40, 42, 42), (55, 59, 61), (56, 58, 59)]:
            verify(*case)
    else:
        sys.exit(__doc__)
