#!/usr/bin/env python3
"""Check ring saturation independently by local DFS and path-length DP.

Run python3 verify_ring.py [ell ...]. Standard library only, without -O.
For each example the host is K_{4*ell,4*ell}. All missing pairs are
covered; interchangeable leaves are counted with their multiplicities.
Full-arc paths are verified compositionally: the bit at position d in a
DP entry certifies an actual concatenation of length d. This avoids
writing billions of individual vertex IDs. No search in an unbounded
family, and no assertion of machine formalization, is intended.
"""
from collections import Counter
import sys

if not __debug__:
    raise RuntimeError("Run without -O.")


def verify(ell):
    assert ell >= 431
    L = ell-1
    t = 4
    while 2**(t+2) + 1 + 2*(t+2) <= L//10:
        t += 1
    weights = [2, 3] + [2**j for j in range(2, t+1)]
    period = sum(w+2 for w in weights)
    k, filler = divmod(2*L-7, period)
    assert 20-1 <= k < 40
    # Positive entries are regular gadgets, 0 marks a twin gate,
    # -1 is an isolated connector edge (as a two-terminal gadget).
    types = [0, -1, -1, -1, 0] + [-1]*filler + weights*k
    n = len(types)
    adj = [set() for _ in types]   # initially just the n interface vertices
    owner = list(range(n))         # each interface belongs to its outgoing cell
    pieces = []
    anchors = []
    for c, w in enumerate(types):
        left, right = c, (c+1) % n
        local = {left: [], right: []}

        def vertex():
            v = len(adj)
            adj.append(set())
            owner.append(c)
            local[v] = []
            return v

        def edge(u, v):
            assert u != v and u not in adj[v]
            adj[u].add(v)
            adj[v].add(u)
            local[u].append(v)
            local[v].append(u)

        if w == -1:
            edge(left, right)
        elif w == 0:
            for z in range(2):
                v = vertex()
                if not z:
                    anchors.append(v)
                edge(left, v)
                edge(v, right)
        else:
            A = [vertex(), vertex()]
            B = [vertex(), vertex()]
            for a in A:
                edge(left, a)
                for b in B:
                    v = a
                    for _ in range(w-1):
                        z = vertex()
                        edge(v, z)
                        v = z
                    edge(v, b)
            for b in B:
                edge(b, right)
        pieces.append(local)
        assert len(local) < 2*ell

    # Color actual edges, rather than relying on the layer coordinates.
    color = {0: 0}
    queue = [0]
    for v in queue:
        for u in adj[v]:
            if u not in color:
                color[u] = 1-color[v]
                queue.append(u)
            assert color[v] != color[u]
    sides = [[v for v in range(len(adj)) if color[v] == s] for s in (0, 1)]
    assert len(color) == len(adj)
    assert all(len(S) <= 4*ell for S in sides)
    x, y = sorted(anchors, key=lambda a: color[a])
    assert (color[x], color[y]) == (0, 1)

    # Exhaustively find all terminal paths inside every piece. Record a
    # shortest left and right segment for each vertex, as (length, mask).
    left_seg, right_seg, alt_left, alt_right = {}, {}, {}, {}
    lengths = []
    for c, local in enumerate(pieces):
        R = (c+1) % n
        paths = []

        def dfs(P):
            if P[-1] == R:
                paths.append(P)
            else:
                for v in local[P[-1]]:
                    if v not in P:
                        dfs(P+[v])

        dfs([c])
        lengths.append(sorted({len(P)-1 for P in paths}))
        d = lengths[-1][0]

        def record(dest, v, P):
            assert len(P) == len(set(P)) and P[-1] == v
            assert all(b in local[a] for a, b in zip(P, P[1:]))
            dest[v] = (len(P)-1, sum(1 << z for z in P))

        for P in paths:
            if len(P)-1 == d:
                for j, v in enumerate(P[:-1]):
                    if v not in left_seg:
                        record(left_seg, v, P[:j+1])
                        record(right_seg, v, P[j:][::-1])
        if types[c] == 0:
            a = next(z for z in anchors if owner[z] == c)
            b = next(z for z in local[c] if z != a)
            record(alt_left, a, [c, b, R, a])
            record(alt_right, a, [R, b, c, a])

    assert len(left_seg) == len(right_seg) == len(adj)

    def extend(bits, choices):
        out = 0
        for d in choices:
            out |= bits << d
        return out

    # A cycle either stays in one piece (size already checked) or uses
    # the whole ring. Compute every attainable length in the latter case.
    full = 1
    for ds in lengths:
        full = extend(full, ds)
    assert not (full >> (2*ell)) & 1
    assert (full & -full).bit_length()-1 == 2*L

    # mid[g][h] gives all lengths from R_g to L_h, excluding the two
    # endpoint pieces. If g==h it traverses all other pieces.
    mid = [[0]*n for _ in types]
    for g in range(n):
        bits = 1
        for step in range(1, n+1):
            h = (g+step) % n
            mid[g][h] = bits
            bits = extend(bits, lengths[h])

    def forward(u, v, need, su, sv):
        g, h = owner[u], owner[v]
        du, mu = su
        dv, mv = sv
        gap = need-du-dv
        if gap < 0 or not (mid[g][h] >> gap) & 1:
            return False
        # The two explicit endpoint fragments must be disjoint, except
        # for the common junction if the middle arc is empty.
        junction = (1 << h) if (g+1) % n == h else 0
        if (mu & mv) != junction:
            return False
        # All other vertices of a nonempty middle arc are outside both
        # endpoint pieces. For g==h both junctions are in this same piece,
        # but the disjointness test prevents either from being reused.
        return True

    def available(u, v, need, allow_gate=False):
        if forward(u, v, need, right_seg[u], left_seg[v]):
            return "forward"
        if forward(v, u, need, right_seg[v], left_seg[u]):
            return "backward"
        if allow_gate:
            if forward(u, v, need, alt_right[u], left_seg[v]):
                return "gate_right"
            if forward(v, u, need, right_seg[v], alt_left[u]):
                return "gate_left"
        raise AssertionError((ell, u, v, need))

    count = Counter()
    for u in sides[0]:
        for v in sides[1]:
            if v not in adj[u]:
                count["core_"+available(u, v, 2*ell-1)] += 1
    M = 4*ell
    left_leaves, right_leaves = M-len(sides[0]), M-len(sides[1])
    for anchor, side, multiplicity in ((x, 0, right_leaves), (y, 1, left_leaves)):
        for v in sides[side]:
            if v != anchor:
                count["leaf_"+available(anchor, v, 2*ell-2, True)] += multiplicity
    available(x, y, 2*ell-3)
    count["both_leaves"] += left_leaves * right_leaves
    edges = sum(map(len, adj))//2 + left_leaves + right_leaves
    excess = 3*k*(t+1) + 2
    assert edges == 2*M + excess and sum(count.values()) == M*M - edges
    print(f"ell={ell}, t={t}, periods={k}, filler={filler}, "
          f"core=({len(sides[0])},{len(sides[1])}), excess={excess}, "
          f"missing={sum(count.values())}, {dict(sorted(count.items()))}", flush=True)


if __name__ == "__main__":
    for sample in list(map(int, sys.argv[1:])) or [431, 432, 770, 771]:
        verify(sample)
