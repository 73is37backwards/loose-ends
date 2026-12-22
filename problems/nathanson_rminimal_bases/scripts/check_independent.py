#!/usr/bin/env python3
"""Finite independent checks for Nathanson Problem 20 (not a proof).

Exact integer arithmetic; repetitions permitted. The witness enumeration uses
only the finite set of complement candidates, since a target of residue h-1
must have precisely h-1 residue-one summands and one residue-zero summand.
The direct literal h-tuple check on that restricted set does not use tag
coefficients or the proof of uniqueness.
"""
from collections import Counter
from itertools import combinations_with_replacement


def sums(D, k):
    return set(map(sum, combinations_with_replacement(sorted(D), k)))


def stage(h, r, D, F, M, j, S):
    k = h - 1
    selected_c = sorted(x // h for x in S if x % h == 0)
    selected_b = sorted(x // h for x in S if x % h == 1)
    assert len(S) == r == len(selected_c) + len(selected_b)
    assert all(x <= M and x not in F for x in selected_c)
    assert all(x <= M and x in D for x in selected_b)
    a, m = len(selected_c), r * (k - 1)
    v = a + m
    u = len(D) + 2 * r * k
    L = M + j + j*j*(len(F) + u**k + u)
    R = (4*k+4)*(v+1) + 4*m + 4*k + 3
    G = 2*k*(M+L+1)*(a+1) + 4*(M+L+1) + 2*M + 1
    W = [(G+1)*R**i for i in range(m)]
    T = (G+1)*R**m
    N = k*T
    w = h*N+k
    new, E, planted = set(), set(), set()
    for i, d in enumerate(selected_c + selected_b):
        tags = W[i*(k-1):(i+1)*(k-1)]
        vals = [T+x for x in tags]
        if i < a:
            vals += [T-d-sum(tags)]
            q = d
            bvals = vals
        else:
            q = T-d-sum(tags)
            bvals = vals + [d]
            assert L < q <= N
        new.update(vals)
        E.add(q)
        planted.add(tuple(sorted([h*x+1 for x in bvals] + [h*q])))
    assert len(new) == v and all(L < x <= N for x in new)
    assert D.isdisjoint(new) and E.isdisjoint(F)
    assert len(E) == len(planted) == r
    assert all(sum(rep) == w and len(rep) == h for rep in planted)
    assert len(set().union(*map(set, planted))) == h*r
    D2 = D | new
    candidates = {N-t for t in sums(D2, k) if t <= N}
    H = candidates-E
    assert E <= candidates and all(L < x <= N for x in H)
    F2 = F | H
    assert F.isdisjoint(H) and (candidates-F2) == E

    # Literal h-sum enumeration, with repetition, on all compatible
    # surviving terms. Omitting other C terms cannot change this target:
    # each valid representation has precisely k B terms and a C candidate.
    B = {h*x+1 for x in D2}
    def literal(quotients):
        A = B | {h*d for d in quotients}
        return {rep for rep in combinations_with_replacement(sorted(A), h)
                if sum(rep) == w}
    assert literal(E) == planted
    # Negative controls: remove a planted complement or restore a deleted one.
    q = min(E)
    assert len(literal(E-{q})) == r-1
    assert H and len(literal(E|{min(H)})) > r
    return D2, F2, N, len(H)


def collision_count(D, anchors, k):
    # Every nonzero delta with at least one candidate occurs in this loop.
    counts = Counter(t-s for t in sums(D,k) for s in anchors if t != s)
    return len(counts), max(counts.values(), default=0)


def main():
    cases = checked_deltas = deletions = 0
    for h in (3, 4):
        for r in (2, 3):
            k = h-1
            base = 4*k+2
            D = {base**i for i in range(2*r*k)}
            anchor_groups = [tuple(base**i for i in range(j*k,(j+1)*k))
                             for j in range(2*r)]
            anchor_sums = [sum(x) for x in anchor_groups]
            F = set()
            M = max(r,base**(2*r*k))
            # Three sequential stages: all C, all B, mixed.
            selections = [
                {h*(max(anchor_sums)-x) for x in anchor_sums[:r]},
                {h*x+1 for x in sorted(D)[:r]},
                {0} | {h*x+1 for x in sorted(D)[r:2*r-1]},
            ]
            for j,S in enumerate(selections, 1):
                D,F,M,deleted = stage(h,r,D,F,M,j,S)
                n, maximum = collision_count(D,anchor_sums,k)
                assert maximum == r # chosen all-C stage saturates the bound
                cases += 1
                checked_deltas += n
                deletions += deleted
                print(f"h={h} r={r} stage={j}: {n} nonzero deltas; max={maximum}")
            # Negative control: adding the translated anchor points gives
            # 2r candidate sums, all translated by k (nonzero).
            bad_D = D | {x+1 for group in anchor_groups for x in group}
            _, maximum = collision_count(bad_D,anchor_sums,k)
            assert maximum == 2*r
    print(f"PASS: {cases} stages, {checked_deltas} nonzero delta cases, "
          f"{deletions} deletions; all negative controls detected.")


if __name__ == "__main__":
    main()

