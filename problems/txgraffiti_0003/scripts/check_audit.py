"""Independent exact gadget checks and bridge comparison (standard library).

The prior clause list is the graph in Afrasyab, arXiv:2609.10783v1,
Appendix A, attributed there to Zenodo 21852504.
"""

from collections import deque
from itertools import product

GADGET = [
    (2, -1, 8), (2, -6, -5), (-7, -4, 5), (-1, 7, -2),
    (-7, 6, 3), (7, 3, 1), (-2, 8, -5), (4, 5, -6),
    (-3, -4, 1), (6, 4, -3),
]

PRIOR = [
    (1, 9, -11), (-4, -10, -13), (1, -9, -14), (2, 6, 14),
    (-5, -6, 15), (2, -3, 15), (3, 5, -9), (-6, -12, -15),
    (-1, 5, -11), (4, -7, -15), (-2, 8, -12), (3, 9, 11),
    (-4, -8, 10), (7, -8, 13), (4, 7, -13), (-2, -7, 14),
    (-3, 11, -14), (8, 10, 12), (-10, 12, 13), (-1, -5, 6),
]


def gadget_costs(outer_true):
    costs = []
    for assignment in product((-1, 0, 1), repeat=7):
        a = (0,) + assignment + ((1 if outer_true else -1),)
        unsatisfied = [
            clause for clause in GADGET
            if not any(a[abs(x)] == (1 if x > 0 else -1) for x in clause)
        ]
        literals = {x for clause in unsatisfied for x in clause}
        if all(a[i] != 0 or (i in literals and -i in literals)
               for i in range(1, 8)):
            costs.append(sum(x != 0 for x in assignment) + len(unsatisfied))
    return costs


def graph(clauses):
    g = {i: set() for i in list(range(1, 16)) + list(range(-15, 0))
         + [100 + j for j in range(20)]}

    def add_edge(u, v):
        g[u].add(v)
        g[v].add(u)

    for i in range(1, 16):
        add_edge(i, -i)
    for j, clause in enumerate(clauses):
        for literal in clause:
            add_edge(100 + j, literal)
    assert len(g) == 50 and all(len(neighbours) == 3 for neighbours in g.values())
    return g


def reachable(g, start, removed_edge=None):
    seen = {start}
    queue = deque([start])
    while queue:
        u = queue.popleft()
        for v in g[u]:
            if v in seen or frozenset((u, v)) == removed_edge:
                continue
            seen.add(v)
            queue.append(v)
    return seen


def bridges(g):
    assert len(reachable(g, 1)) == len(g)
    return [(u, v) for u in g for v in g[u]
            if u < v and len(reachable(g, u, frozenset((u, v)))) < len(g)]


def main():
    assert bridges({1: {2}, 2: {1, 3}, 3: {2}}) == [(1, 2), (2, 3)]
    assert bridges({1: {2, 3}, 2: {1, 3}, 3: {1, 2}}) == []
    false, true = gadget_costs(False), gadget_costs(True)
    assert (len(false), min(false)) == (813, 8)
    assert (len(true), min(true)) == (443, 7)
    clauses = [
        tuple((15 if copy == 0 else -15) if abs(x) == 8
              else (abs(x) + 7 * copy) * (1 if x > 0 else -1) for x in clause)
        for copy in range(2) for clause in GADGET
    ]
    assert bridges(graph(clauses)) == [(-15, 15)]
    assert bridges(graph(PRIOR)) == []
    print("Gadget: 813 valid outer-false, 443 valid outer-true; minima 8 and 7.")
    print("Bridge counts: repository 1, prior graph 0; non-isomorphic.")


if __name__ == "__main__":
    main()
