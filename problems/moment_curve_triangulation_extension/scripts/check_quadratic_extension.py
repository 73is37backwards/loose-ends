#!/usr/bin/env python3
"""Check the quadratic extension algorithm for the 3-dimensional moment curve.

Usage: python3 check_quadratic_extension.py
Checks every persistent graph on 2--7 ordered vertices against a separate
bistellar-flip oracle for triangulations on 4--9 vertices. Checks 360 seeded
prescribed-face inputs against all extensions, validates their faces literally,
then checks six larger examples up to 128 vertices and rejects a mutant.

Expected last line: PASS: quadratic extension checks (d=3).
Use --mutant to intentionally omit the piercing rectangles. The five-point
fixture then prints a failure and exits nonzero.

The finite checks support the general proof; they do not prove the runtime.
"""

import argparse
from collections import deque
from itertools import combinations
from math import comb, prod
from random import Random


class CheckFailure(Exception):
    """The independent checker found a violated requirement."""


def require(condition, message):
    if not condition:
        raise CheckFailure(message)


def extend(n, maximal_faces, *, omit_piercing=False):
    """Return tetrahedra of the greatest-edge extension in moment-curve order.

    Vertices are integers 0,...,n-1. The input is a list of maximal simplices of
    a geometric complex; records need not be sorted and redundant faces are
    harmless. For the finished algorithm, the two outside vertices are
    universal, and the internal graph is the greatest persistent subgraph of
    the graph of non-piercing edges.
    """
    if n < 4:
        raise ValueError("the 3-dimensional problem needs at least four vertices")

    stride = n + 1
    diff = [0] * (stride * stride)
    required = bytearray(n * n)
    for record in maximal_faces:
        face = sorted(record)
        if not (1 <= len(face) <= 4 and len(set(face)) == len(face)
                and all(isinstance(v, int) and 0 <= v < n for v in face)):
            raise ValueError("invalid simplex index list")
        for a, b in combinations(face, 2):
            required[a * n + b] = 1
        if not omit_piercing:
            for a, b, c in combinations(face, 3):
                if a + 1 == b or b + 1 == c:
                    continue
                # Discrete rectangle: a < u < b and b < v < c.
                diff[(a + 1) * stride + b + 1] += 1
                diff[b * stride + b + 1] -= 1
                diff[(a + 1) * stride + c] -= 1
                diff[b * stride + c] += 1

    for u in range(n):
        row_sum = 0
        row = u * stride
        for v in range(n):
            pos = row + v
            row_sum += diff[pos]
            diff[pos] = row_sum + (diff[pos - stride] if u else 0)

    edge = bytearray(n * n)
    for v in range(1, n):
        edge[v] = 1
    for u in range(1, n - 1):
        edge[u * n + n - 1] = 1
    # Compute internal rows right-to-left. In row i, p is its greatest
    # supported neighbor already encountered and is the only split to test.
    for i in range(n - 3, 0, -1):
        p = i + 1
        edge[i * n + p] = 1
        for j in range(i + 2, n - 1):
            if diff[i * stride + j] == 0 and edge[p * n + j]:
                edge[i * n + j] = 1
                p = j

    if any(wanted and not actual for wanted, actual in zip(required, edge)):
        raise ValueError("the constraints admit no extension")

    # Froese--Renken's inverse formula. The arrays store strictly previous /
    # next neighbors, so update the retained value after using it.
    previous = [0] * (n * n)
    for j in range(2, n - 1):
        left = 0
        for i in range(1, j):
            pos = i * n + j
            if edge[pos]:
                previous[pos] = left
                left = i

    facets = []
    for i in range(1, n - 2):
        right = n - 1
        for j in range(n - 2, i, -1):
            pos = i * n + j
            if edge[pos]:
                facets.append((previous[pos], i, j, right))
                right = j
    return tuple(facets)


def complex_faces(facets):
    """Literally enumerate all nonempty faces of the tetrahedra."""
    return frozenset(face for cell in facets for k in range(1, 5)
                     for face in combinations(cell, k))


def edges_of(facets):
    return frozenset(edge for cell in facets for edge in combinations(cell, 2))


def interlace5(left, right):
    """Independent five-point circuit check, including shared unused vertices."""
    x = y = 0
    for v in sorted(set(left) | set(right)):
        a, b = x, y
        if v in left:
            x = max(a, b + 1)
        if v in right:
            y = max(b, a + 1)
    return max(x, y) >= 5


def normalized_volume(cell):
    """Six times the volume at t_i=i, by the Vandermonde determinant."""
    return prod(b - a for a, b in combinations(cell, 2))


def pulling(n):
    """The pulling triangulation at vertex 0."""
    return frozenset((0, a, a + 1, n - 1) for a in range(1, n - 2))


def check_geometric(n, facets, initial, *, check_overlap=True):
    require(facets, "no tetrahedra returned")
    require(len(facets) == len(set(facets)), "duplicate tetrahedron")
    require(all(len(s) == 4 and 0 <= s[0] < s[1] < s[2] < s[3] < n for s in facets),
            "invalid tetrahedron")
    faces = complex_faces(facets)
    for record in initial:
        face = tuple(sorted(record))
        require(face in faces, f"prescribed face {face} is missing")
    if check_overlap:
        require(not any(interlace5(s, t) for s, t in combinations(facets, 2)),
                "two tetrahedra overlap outside their common face")
    expected = sum(map(normalized_volume, pulling(n)))
    require(sum(map(normalized_volume, facets)) == expected, "wrong exact signed-free volume")
    return faces


def flip_triangulations(n):
    """Enumerate from a pulling fan, by literal five-point bistellar flips."""
    moves = []
    for a, b, c, d, e in combinations(range(n), 5):
        small = frozenset(((a, b, c, e), (a, c, d, e)))
        large = frozenset(((a, b, c, d), (a, b, d, e), (b, c, d, e)))
        moves.append((small, large))
    start = pulling(n)
    seen = {start}
    pending = deque([start])
    while pending:
        t = pending.popleft()
        for small, large in moves:
            if small <= t:
                u = (t - small) | large
            elif large <= t:
                u = (t - large) | small
            else:
                continue
            if u not in seen:
                seen.add(u)
                pending.append(u)
    return tuple(sorted(tuple(sorted(t)) for t in seen))


def persistent_edge_sets(n):
    """Independent exhaustive oracle for the internal graph."""
    inner = range(1, n - 1)
    forced = frozenset((i, i + 1) for i in range(1, n - 2))
    optional = tuple((i, j) for i, j in combinations(inner, 2) if i + 1 < j)
    crossing = tuple(combinations(inner, 4))
    out = set()
    for mask in range(1 << len(optional)):
        e = forced | {edge for bit, edge in enumerate(optional) if mask >> bit & 1}
        if any((a, c) in e and (b, d) in e and (a, d) not in e
               for a, b, c, d in crossing):
            continue
        if any(j > i + 1 and not any((i, k) in e and (k, j) in e for k in range(i + 1, j))
               for i, j in e):
            continue
        out.add(frozenset(e))
    return out


def check_small():
    rng = Random(251114176)
    checked = 0
    for n, expected in ((4, 1), (5, 2), (6, 6), (7, 25), (8, 138), (9, 972)):
        table = []
        for t in flip_triangulations(n):
            faces = check_geometric(n, t, ())
            table.append((t, faces, edges_of(t)))
        require(len(table) == expected, f"unexpected triangulation count at n={n}")
        internal = {frozenset((a, b) for a, b in e if a > 0 and b < n - 1)
                    for _, _, e in table}
        require(len(internal) == len(table) and internal == persistent_edge_sets(n),
                f"flip/persistent oracle disagreement at n={n}")

        for trial in range(60):
            witness, faces, _ = rng.choice(table)
            # Tiny samples from an independently enumerated triangulation,
            # sometimes including an entire input tetrahedron.
            pool = sorted(f for f in faces if len(f) in (2, 3))
            initial = rng.sample(pool, k=rng.randrange(min(7, len(pool)) + 1))
            if trial % 4 == 0:
                initial.append(rng.choice(witness))
            if trial % 7 == 0:
                initial.append((rng.randrange(n),))
            feasible = [(t, e) for t, f, e in table if all(s in f for s in initial)]
            require(feasible, f"oracle has no extension at n={n} trial={trial}")
            # A greatest graph has the union of all feasible edge sets.
            greatest = frozenset().union(*(e for _, e in feasible))
            literal = tuple(s[::-1] if rng.randrange(2) else s for s in initial)
            output = extend(n, literal)
            check_geometric(n, output, literal)
            require(edges_of(output) == greatest, f"not the greatest skeleton at n={n} trial={trial}")
            require(tuple(sorted(output)) in {t for t, _ in feasible},
                    f"tetrahedron list differs from the literal oracle at n={n}")
            checked += 1
        print(f"n={n}: {len(table)} triangulations; 60 prescribed-face comparisons")
    return checked


def check_larger():
    for n in (16, 24, 32, 48, 64, 128):
        input_faces = tuple(t for a, t in enumerate(sorted(pulling(n))) if a % 4 == 0)
        check_geometric(n, extend(n, input_faces), input_faces, check_overlap=False)
    n = 128
    dense = extend(n, combinations(range(n), 2))
    # Extra literal check of the complete interior graph, using the explicit
    # tetrahedra rather than merely their number.
    expected = {(i - 1, i, j, j + 1) for i, j in combinations(range(1, n - 1), 2)}
    require(set(dense) == expected and len(dense) == comb(n - 2, 2),
            "wrong complete-graph extension")
    print(f"larger checks: 6 partially prescribed inputs, plus {len(dense)} dense tetrahedra at n={n}")


def mutant_trial(omit_piercing):
    # Edge (1,3) pierces the required triangle (0,2,4). Forgetting the
    # rectangle forces the complete internal graph, which loses that face.
    initial = ((0, 2, 4),)
    output = extend(5, initial, omit_piercing=omit_piercing)
    check_geometric(5, output, initial)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--mutant", action="store_true", help="omit the piercing rectangles")
    args = parser.parse_args()
    try:
        mutant_trial(args.mutant)
        if args.mutant:
            raise CheckFailure("the deliberately wrong variant was not detected")
        checked = check_small()
        require(checked == 360, "unexpected number of prescribed-face cases")
        check_larger()
        try:
            mutant_trial(True)
        except CheckFailure as problem:
            require(str(problem) == "prescribed face (0, 2, 4) is missing",
                    f"mutant failed for the wrong reason: {problem}")
            print(f"mutant rejected: {problem}")
        else:
            raise CheckFailure("the deliberately wrong variant was not detected")
    except CheckFailure as problem:
        parser.exit(1, f"FAIL: {problem}\n")
    print("PASS: quadratic extension checks (d=3).")


if __name__ == "__main__":
    main()
