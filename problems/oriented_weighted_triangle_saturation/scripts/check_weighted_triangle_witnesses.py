#!/usr/bin/env python3
"""Check the explicit witnesses for unequal directed-triangle saturation.

The forbidden graph is the independent C3(a,b,c) plus a disjoint directed
edge. A copy need not be induced: only the required directions between
its classes and the disjoint edge are tested. This script checks the
listed constructions, not the general theorem or its lower bounds.
"""

from dataclasses import dataclass
from itertools import combinations


def check(condition, message):
    if not condition:
        raise RuntimeError(message)


def vertices(mask):
    while mask:
        least = mask & -mask
        yield least.bit_length() - 1
        mask ^= least


def mask_of(items):
    result = 0
    for v in items:
        result |= 1 << v
    return result


class Digraph:
    def __init__(self, order):
        self.order = order
        self.out = [0] * order
        self.inc = [0] * order

    def add(self, x, y):
        check(x != y and not self.adjacent(x, y), f"not a missing pair: {x}, {y}")
        self.out[x] |= 1 << y
        self.inc[y] |= 1 << x

    def remove(self, x, y):
        check(self.has_arc(x, y), f"not an arc: {x}, {y}")
        self.out[x] &= ~(1 << y)
        self.inc[y] &= ~(1 << x)

    def has_arc(self, x, y):
        return bool(self.out[x] & (1 << y))

    def adjacent(self, x, y):
        return bool((self.out[x] | self.inc[x]) & (1 << y))

    def arc_count(self):
        return sum(row.bit_count() for row in self.out)

    def active_vertices(self):
        return mask_of(v for v in range(self.order) if self.out[v] or self.inc[v])


def common_neighbors(start, rows, group):
    for v in group:
        start &= rows[v]
    return start


def find_forbidden(graph, weights):
    """Return concrete image sets A,B,C and endpoints x,y, or None."""
    a, b, c = weights
    active = graph.active_vertices()
    if active.bit_count() < a + b + c + 2:
        return None

    for A in combinations(vertices(active), a):
        used_a = mask_of(A)
        # B receives every arc from A; C sends every arc to A.
        pools = active & ~used_a
        choices_b = common_neighbors(pools, graph.out, A)
        choices_c = common_neighbors(pools, graph.inc, A)
        if choices_b.bit_count() < b or choices_c.bit_count() < c:
            continue
        for B in combinations(vertices(choices_b), b):
            used_ab = used_a | mask_of(B)
            # In addition to C -> A, require B -> C.
            available = common_neighbors(choices_c & ~used_ab, graph.out, B)
            if available.bit_count() < c:
                continue
            for C in combinations(vertices(available), c):
                outside = active & ~(used_ab | mask_of(C))
                for x in vertices(outside):
                    ys = graph.out[x] & outside
                    if ys:
                        y = (ys & -ys).bit_length() - 1
                        return A, B, C, x, y
    return None


def verify_witness(graph, weights, witness):
    """Cross-check a positive result using literal arc membership, not masks."""
    A, B, C, x, y = witness
    check(tuple(map(len, (A, B, C))) == weights, "incorrect copy weights")
    used = set(A) | set(B) | set(C) | {x, y}
    check(len(used) == sum(weights) + 2, "copy classes or disjoint edge overlap")
    check(all(0 <= z < graph.order for z in used), "vertex outside host")
    for left, right in ((A, B), (B, C), (C, A)):
        check(all(graph.has_arc(v, w) for v in left for w in right),
              "a required cross arc is absent")
    check(graph.has_arc(x, y), "the disjoint arc is absent")


@dataclass(frozen=True)
class Case:
    name: str
    weights: tuple
    block_size: int
    quotient_order: int
    quotient_step: int
    complete_inside: bool
    expected_arcs: int


def construct(case, isolated=2):
    """Cyclic quotient; the filled C3 case uses both kinds of 3-vertex tournament."""
    s = case.block_size
    q = case.quotient_order
    vertices_with_labels = [(i, p) for i in range(q) for p in range(s)]
    graph = Digraph(len(vertices_with_labels) + isolated)
    for x, (i, p) in enumerate(vertices_with_labels):
        for y, (j, r) in enumerate(vertices_with_labels):
            if i != j:
                forward = 1 <= (j - i) % q <= case.quotient_step
            elif not case.complete_inside:
                forward = False
            elif i == 1 and s == 3:
                forward = (r - p) % 3 == 1
            else:
                forward = p < r
            if forward:
                graph.add(x, y)
    return graph


def verify_saturation(case):
    graph = construct(case)
    count = graph.arc_count()
    check(count == case.expected_arcs, f"{case.name}: unexpected arc count {count}")
    forbidden = find_forbidden(graph, case.weights)
    if forbidden is not None:
        verify_witness(graph, case.weights, forbidden)
        raise RuntimeError(f"{case.name}: original host contains the forbidden graph")
    tested = 0
    for x in range(graph.order):
        for y in range(x + 1, graph.order):
            if graph.adjacent(x, y):
                continue
            for tail, head in ((x, y), (y, x)):
                graph.add(tail, head)
                witness = find_forbidden(graph, case.weights)
                check(witness is not None,
                      f"{case.name}: adding {tail}->{head} did not saturate")
                verify_witness(graph, case.weights, witness)
                graph.remove(tail, head)
                tested += 1
    expected_tests = graph.order * (graph.order - 1) - 2 * count
    check(tested == expected_tests, f"{case.name}: insertion coverage mismatch")
    print(f"{case.name}: weights={case.weights}, n={graph.order}, "
          f"arcs={count}, tested={tested}, PASS")
    return tested


def verify_mutant(case):
    graph = construct(case)
    # Vertices 0 and 1 belong to the same formerly independent block.
    graph.add(0, 1)
    witness = find_forbidden(graph, case.weights)
    check(witness is not None, "the internal-arc mutant was not rejected")
    verify_witness(graph, case.weights, witness)
    check(witness[-2:] == (0, 1), "the new internal arc was not the disjoint edge")
    print(f"mutant {case.name} + (0->1): rejected (found forbidden copy)")


def main():
    cases = (
        Case("three tournaments", (3, 3, 2), 3, 3, 1, True, 36),
        Case("independent C3", (4, 4, 2), 4, 3, 1, False, 48),
        Case("independent R5, u=2", (4, 2, 2), 2, 5, 2, False, 40),
        Case("independent R5, u=3", (6, 3, 3), 3, 5, 2, False, 90),
        Case("R5 seed, u=1 (outside main range)", (2, 1, 1), 1, 5, 2, False, 10),
    )
    total = sum(verify_saturation(case) for case in cases)
    verify_mutant(cases[1])
    print(f"PASS: {len(cases)} hosts, {total} oriented insertions, 1 rejected mutant.")


if __name__ == "__main__":
    main()
