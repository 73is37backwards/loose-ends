"""Small adversarial tests for the completion theorem. Run with python3, no -O.

Exhaust signed leaves with one fixed negative face through (k,n)=(4,7)
and total at most k(k-2), using z3-solver. Expect 24 equality cases at
(3,6) and (4,7) and no smaller examples. Test all one-block exchanges
of the Witt system on 12 points, plus all pairs through a fixed
nonblock. Check the numerical inequalities through k=500. Construct a large set on nine points
and check that the extension threshold for triples cannot be raised.
"""
from itertools import combinations
from math import comb
from z3 import Bool, Or, SolverFor, PbEq, is_true, sat, unsat


def subsets(s, r):
    return {frozenset(t) for t in combinations(s, r)}


def boundary(a):
    return {a - {x} for x in a}


def signed(k, n):
    ground = set(range(n))
    fixed = frozenset(range(k-1))
    outside = ground - fixed
    var = {e: Bool(str(tuple(sorted(e)))) for e in subsets(ground, k-1) - {fixed}}
    solver = SolverFor("QF_FD")
    for r in range(k-1):
        for t in subsets(ground, r):
            terms = [(b, 1) for e, b in var.items() if t <= e]
            bound = len(terms) if r else k*(k-2)+1
            solver.add(Or([PbEq(terms, j) for j in range(int(t <= fixed), bound+1, k-r)]))
    got = set()
    while True:
        status = solver.check()
        if status == unsat:
            break
        assert status == sat
        model = solver.model()
        pos = frozenset(e for e, b in var.items() if is_true(model.eval(b)))
        assert len(pos) == (k-1)**2
        got.add(pos)
        solver.add(Or([b != (e in pos) for e, b in var.items()]))
    # Generate the predicted families directly, independently of the solver.
    from itertools import permutations
    expected = set()
    for z, *ys in permutations(outside, k):
        a = fixed | {z}
        pos = set()
        for i, y in zip(sorted(fixed), ys):
            p = (a - {i}) | {y}
            pos.update(boundary(p) - {a - {i}})
        expected.add(frozenset(pos))
    assert got == expected
    print('signed', k, n, len(got))


def witt():
    # Extended ternary Golay supports, as in completed_matching.py.
    from itertools import product
    blocks = set()
    for u in product(range(3), repeat=6):
        w = [0]*11
        for i, t in enumerate(u):
            for j, a in enumerate((-1, 0, 1, -1, 1, 1)):
                w[i+j] += t*a
        w.append(-sum(w))
        b = frozenset(i for i, t in enumerate(w) if t % 3)
        if len(b) == 6:
            blocks.add(b)
    assert len(blocks) == 132
    index = {f: b for b in blocks for f in boundary(b)}
    assert len(index) == comb(12, 5)
    nonblocks = subsets(range(12), 6) - blocks
    for a in nonblocks:
        removed = {index[f] for f in boundary(a)}
        assert len(removed) == 6
        leave = set().union(*(boundary(b) for b in removed)) - boundary(a)
        assert len(leave) == 30
        # Negative control. A deficit of k-1 need not permit even one addition.
        candidates = {e | {x} for e in leave for x in range(12) if x not in e}
        assert not any(boundary(b) <= leave for b in candidates)
        # The missing faces of these almost complete boundaries give back the center.
        assert all(len(boundary(b) - leave) == 1 for b in removed)
        missing = set().union(*(boundary(b)-leave for b in removed))
        assert missing == boundary(a)
    print('Witt exchanges', len(nonblocks))

    a = min(nonblocks, key=sorted)
    adj = {b: {index[f] for f in boundary(b)} for b in nonblocks}
    sizes = {8: 0, 9: 0, 10: 0}
    for c in nonblocks:
        if len(a & c) > 4:
            continue
        removed = adj[a] | adj[c]
        d = len(removed)-2
        sizes[d] += 1
        if d <= 9:
            assert not any(adj[b] <= removed and len(a & b) <= 4 and len(c & b) <= 4
                           for b in nonblocks)
    assert sizes == {8: 15, 9: 120, 10: 626}
    print('pair exchanges by deficiency', sizes)
    for k in range(16, 501):
        assert 2**(2*k) >= (2*k*k)**3
        assert all(k*k*t > (2*k-3+t)*(k+2*t-2) for t in range(3, 2*k+1))


def triples():
    ground = range(9)
    triples = subsets(ground, 3)
    pairs = subsets(ground, 2)
    through = {e: [b for b in triples if e < b] for e in pairs}

    def systems(left, blocks):
        if not left:
            yield frozenset(blocks)
            return
        for b in through[min(left, key=sorted)]:
            if boundary(b) <= left:
                yield from systems(left-boundary(b), blocks+[b])

    choices = list(systems(pairs, []))
    assert len(choices) == 840

    def cover(left, available):
        if not left:
            return []
        t = min(left, key=sorted)
        for s in available:
            if t in s:
                result = cover(left-s, [q for q in available if q.isdisjoint(s)])
                if result is not None:
                    return [s] + result
        return None

    colors = cover(triples, choices)
    assert len(colors) == 7
    a = min(colors[0], key=sorted)
    holes = {b for b in colors[1] if len(a & b) == 2}
    assert len(holes) == 3
    wrong = (colors[1] - holes) | {a}
    assert all(len(b & c) < 2 for b, c in combinations(wrong, 2))
    assert not any(wrong <= q for q in choices)
    # Exhaust deletions of one or two vertices from this example.
    for d in (1, 2):
        for deleted in subsets(triples, d):
            for s in colors:
                if s & deleted:
                    assert sum(s-deleted <= q for q in choices) == 1
    print('large set S(2,3,9)', len(colors), 'deletions', 84 + comb(84, 2))


if __name__ == '__main__':
    for args in [(3, 5), (3, 6), (4, 6), (4, 7)]:
        signed(*args)
    witt()
    triples()
