#!/usr/bin/env python3
"""Independent exact sanity checks for the clique-transversal proof.

Exhaust all labeled simple graphs on at most five vertices. These tests check
finite structural identities and the local weighted estimate; the asymptotic
parameter bound is proved in Lean (its hypotheses do not hold for tiny graphs).
No floating point arithmetic or external packages are used.
"""
from fractions import Fraction
from itertools import combinations
from collections import Counter, defaultdict


def subsets(mask):
    a = mask
    while True:
        yield a
        if not a:
            break
        a = (a - 1) & mask


def vertices(mask):
    while mask:
        low = mask & -mask
        yield low.bit_length() - 1
        mask ^= low


def adjacency(n, graph):
    adj = [0] * n
    for k, (i, j) in enumerate(combinations(range(n), 2)):
        if graph >> k & 1:
            adj[i] |= 1 << j
            adj[j] |= 1 << i
    return adj


def clique(adj, mask):
    return all((mask ^ (1 << x)) & ~adj[x] == 0 for x in vertices(mask))


def maximal_cliques(adj, restriction):
    """All nonempty maximal cliques, relative to restriction."""
    return [s for s in subsets(restriction) if s and clique(adj, s)
            and not any(clique(adj, s | (1 << x))
                        for x in vertices(restriction ^ s))]


def edge_ordered(adj, s):
    return sum((adj[x] & s).bit_count() for x in vertices(s))


def independent(adj, s):
    return edge_ordered(adj, s) == 0


def allowed(s, forbidden):
    return not any(c & s == c for c in forbidden)


def inspect(n, graph, counts):
    adj = adjacency(n, graph)
    U = (1 << n) - 1
    forb = [c for c in maximal_cliques(adj, U) if c.bit_count() >= 2]
    safe = {s for s in subsets(U) if allowed(s, forb)}
    counts['graphs'] += 1
    counts['safe_sets'] += len(safe)
    d = max(map(int.bit_count, adj), default=0)
    b = max(map(int.bit_count, safe))
    assert b >= d and (d + 1) * b >= n
    for X in safe:
        assert sum((N & X).bit_count() for N in adj) == sum(
            adj[x].bit_count() for x in vertices(X))
        counts['degree_double_counts'] += 1
    for v in range(n):
        R = adj[v]
        bit = 1 << v
        outside = U ^ (R | bit)
        loc = maximal_cliques(adj, R)
        Wsets = {X & outside for X in safe}
        assert Wsets == {W for W in subsets(outside) if W in safe}
        for W in Wsets:
            H0 = {A for A in subsets(R) if W | A in safe}
            H1 = {A for A in subsets(R) if W | A | bit in safe}
            assert 0 in H1 and H1 <= H0
            assert H1 == {A for A in H0 if allowed(A, loc)}
            for A in H0:
                assert set(subsets(A)) <= H0
            for A in subsets(R):
                if A not in H0 and all(B in H0 for B in subsets(A) if B != A):
                    assert clique(adj, A)
                counts['minimal_forbidden_checks'] += 1
            candidates = {}
            for S in H1:
                C = [x for x in vertices(R ^ S) if S | (1 << x) in H0 - H1]
                P = defaultdict(int)
                for x in C:
                    P[adj[x] & S] |= 1 << x
                for T in P.values():
                    assert independent(adj, T)
                    assert set(subsets(T)) <= H0
                    assert all(S | T0 in H0 for T0 in subsets(T))
                    counts['profile_classes'] += 1
                candidates[S] = C
            for A in H0:
                S = max((S for S in H1 if S & A == S), key=int.bit_count)
                assert set(vertices(A ^ S)) <= set(candidates[S])
                counts['candidate_encodings'] += 1
            counts['exterior_fibers'] += 1
            for t in (1, 2):
                D = 2 * t + 1
                base = Fraction(1, D)
                L = max(1, (max(d, 1) - 1).bit_length())
                M = 1 + 2 * t * (L + 1)
                C = 2 * (D * D * (1 + 6 * M)) ** (2 * t)
                assert d <= 2 ** L
                lam = [base ** (2 * (adj[x] & W).bit_count()) for x in range(n)]
                def weight(A):
                    z = base ** edge_ordered(adj, A)
                    for x in vertices(A):
                        z *= lam[x]
                    return z
                w = {A: weight(A) for A in H0}
                wext = base ** edge_ordered(adj, W)
                Z0 = sum(w.values())
                Z1 = sum(w[S] * base ** (2 * S.bit_count()) for S in H1)
                assert 0 < Z1 <= Z0
                for A in H0:
                    assert wext * w[A] == base ** edge_ordered(adj, W | A)
                    counts['absent_weight_identities'] += 1
                for S in H1:
                    assert wext * w[S] * base ** (2 * S.bit_count()) == base ** edge_ordered(adj, W | S | bit)
                    counts['present_weight_identities'] += 1
                for S in H1:
                    for A in H0:
                        if S & A == S:
                            B = A ^ S
                            ext = w[S]
                            for x in vertices(B):
                                ext *= lam[x] * base ** (2 * (adj[x] & S).bit_count())
                            assert ext * base ** edge_ordered(adj, B) == w[A]
                            counts['extension_weight_identities'] += 1
                local_mass = sum(base ** edge_ordered(adj, X) for X in safe if X & outside == W)
                assert local_mass == wext * (Z0 + Z1)
                num0 = sum(A.bit_count() * w[A] for A in H0)
                if num0 < t * Z0:
                    small = {A for A in H0 if A.bit_count() <= 2 * t}
                    assert 2 * sum(w[A] for A in small) >= Z0
                    assert Z0 <= 2 ** M
                    assert Z0 <= C * Z1
                    for S in H1:
                        if S.bit_count() <= 2 * t:
                            total = sum(lam[x] * base ** (2 * (adj[x] & S).bit_count()) for x in candidates[S])
                            assert total <= 6 * M
                    counts['low_occupancy_cases'] += 1
                counts['partition_weight_identities'] += 1


def negative_controls():
    # K2: the local singleton must be forbidden when v is present.
    adj = adjacency(2, 1)
    R = adj[0]
    assert maximal_cliques(adj, R) == [2]
    assert not allowed(R, maximal_cliques(adj, R))
    assert allowed(R, [c for c in maximal_cliques(adj, R) if c.bit_count() >= 2])
    # Triangle: a nonmaximal edge is safe, and has two ordered edges.
    adj = adjacency(3, 7)
    forb = maximal_cliques(adj, 7)
    assert allowed(3, forb) and not allowed(3, [s for s in subsets(7) if s.bit_count() >= 2 and clique(adj, s)])
    assert Fraction(1, 3) ** edge_ordered(adj, 3) != Fraction(1, 3) ** (edge_ordered(adj, 3) // 2)
    # Cone over a P4: two profiles have equal cardinality but differ as sets;
    # grouping by cardinality would incorrectly declare adjacent candidates independent.
    adj = [0] * 5
    for x, y in [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (2, 3), (3, 4)]:
        adj[x] |= 1 << y
        adj[y] |= 1 << x
    R = adj[0]
    S = (1 << 1) | (1 << 4)
    loc = maximal_cliques(adj, R)
    assert allowed(S, loc)
    assert not allowed(S | (1 << 2), loc) and not allowed(S | (1 << 3), loc)
    P, Q = adj[2] & S, adj[3] & S
    assert P != Q and P.bit_count() == Q.bit_count() and adj[2] & (1 << 3)


if __name__ == '__main__':
    counts = Counter()
    negative_controls()
    for n in range(6):
        for graph in range(1 << (n * (n - 1) // 2)):
            inspect(n, graph, counts)
    for name in sorted(counts):
        print(f'{name}: {counts[name]}')
    print('negative controls: 3 passed')
