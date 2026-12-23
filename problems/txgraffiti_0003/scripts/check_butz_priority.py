"""Exact isomorphism certificate for the earlier R6+R6 graph.

Reference: Andrew Butz, counterexamples.json, R6+R6, public commit
524630ff9e66e57e0236b6040d5aa9956500f86d (2026-09-05).
https://github.com/andrewbutz22-cosmic/cubic-domination-counterexamples/blob/524630ff9e66e57e0236b6040d5aa9956500f86d/counterexamples.json
Clause data by Butz, CC BY 4.0. No external dependencies.
"""
from check_audit import GADGET, graph

REFERENCE = [
    (1, 2, 15), (-1, 3, 15), (-1, 2, 4), (1, 3, 5),
    (-2, 4, 6), (-2, -5, -6), (-3, 5, 7), (-3, -6, -7),
    (-4, -5, 7), (-4, 6, -7), (8, 9, -15), (-8, 10, -15),
    (-8, 9, 11), (8, 10, 12), (-9, 11, 13), (-9, -12, -13),
    (-10, 12, 14), (-10, -13, -14), (-11, -12, 14), (-11, 13, -14),
]

# The original script uses signed literals and clause vertices 100..119.
# The reference numbers literal i as 2*(i-1), its negation as 2*i-1,
# and the clauses as 30..49.
BIJECTION = {
    -15: 28, -14: 9, -13: 6, -12: 2, -11: 11,
    -10: 13, -9: 0, -8: 4, -7: 23, -6: 20,
    -5: 16, -4: 25, -3: 27, -2: 14, -1: 18,
    1: 19, 2: 15, 3: 26, 4: 24, 5: 17,
    6: 21, 7: 22, 8: 5, 9: 1, 10: 12,
    11: 10, 12: 3, 13: 7, 14: 8, 15: 29,
    100: 41, 101: 42, 102: 45, 103: 43, 104: 48,
    105: 46, 106: 40, 107: 44, 108: 47, 109: 49,
    110: 31, 111: 32, 112: 35, 113: 33, 114: 38,
    115: 36, 116: 30, 117: 34, 118: 37, 119: 39,
}


def ref_label(v):
    if v >= 100:
        return v - 70
    return 2 * (abs(v) - 1) + int(v < 0)


def edge_set(g, label):
    return {frozenset((label(u), label(v))) for u in g for v in g[u]}


def main():
    clauses = [
        tuple((15 if copy == 0 else -15) if abs(x) == 8
              else (abs(x) + 7 * copy) * (1 if x > 0 else -1) for x in c)
        for copy in range(2) for c in GADGET
    ]
    ours, prior = graph(clauses), graph(REFERENCE)
    assert set(BIJECTION) == set(ours)
    assert set(BIJECTION.values()) == set(range(50))
    target = edge_set(prior, ref_label)
    assert len(target) == 75
    assert edge_set(ours, BIJECTION.__getitem__) == target
    assert {frozenset((BIJECTION[i], BIJECTION[-i])) for i in range(1, 16)} == {
        frozenset((2*i, 2*i+1)) for i in range(15)
    }
    wrong = dict(BIJECTION)
    wrong[1], wrong[2] = wrong[2], wrong[1]
    assert edge_set(ours, wrong.__getitem__) != target
    print("R6+R6: all 50 vertices, 75 edges and 15 matching edges agree; mutation rejected.")


if __name__ == "__main__":
    main()
