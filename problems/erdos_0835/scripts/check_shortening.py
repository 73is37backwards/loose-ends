"""Check the two extensions of a shortened system. Python 3, assertions on.

Test every ordered choice of omitted points in three systems (200 choices).
Check the odd-palette step through 99 and reject even palettes by an explicit
proper four-coloring of the edges of K4. Expect 155117520 and 601080390
vertices for the reduced and full instances at k=16.
"""
from itertools import combinations, permutations, product
from math import comb


def system(k):
    if k == 2:
        return {3, 12}
    if k == 4:
        return {sum(1 << x for x in (a, b, c, d))
                for a, b, c, d in combinations(range(8), 4) if not a ^ b ^ c ^ d}
    # Extended ternary Golay supports.
    blocks = set()
    for u in product(range(3), repeat=6):
        w = [0]*11
        for i, t in enumerate(u):
            for j, a in enumerate((-1, 0, 1, -1, 1, 1)):
                w[i+j] += t*a
        w.append(-sum(w))
        b = sum(1 << j for j, a in enumerate(w) if a % 3)
        if b.bit_count() == 6:
            blocks.add(b)
    return blocks


def add_point(blocks, points, r, a):
    faces = {b ^ x for b in blocks for x in points if x & b}
    assert len(faces) == r*len(blocks)
    blanks = {sum(t) for t in combinations(points, r-1)} - faces
    result = blocks | {a | e for e in blanks}
    covered = {b ^ x for b in result for x in points+[a] if x & b}
    assert len(covered) == r*len(result) == comb(len(points)+1, r-1)
    return result


def check(k):
    full = system(k)
    bits = [1 << i for i in range(2*k)]
    for a, b in permutations(bits, 2):
        v = [x for x in bits if x != a and x != b]
        short = {s ^ a for s in full if s & a and not s & b}
        assert k == 2 or len(short)*(k+1) == comb(2*k-2, k-1)
        first = add_point(short, v, k-1, b)
        dual = {sum(v+[b]) ^ s for s in first}
        assert add_point(dual, v+[b], k, a) == full
    print(k, 2*k*(2*k-1), "verified")


def missing(q):
    ans = []
    for a in range(q):
        seen = {(a+b) % q for b in range(q) if b != a}
        assert len(seen) == q-1
        ans.append((set(range(q))-seen).pop())
    return ans


if __name__ == '__main__':
    for k in (2, 4, 6):
        check(k)
    assert all(len(set(missing(q))) == q for q in range(3, 100, 2))
    assert missing(4) == [0, 2, 0, 2]
    print(comb(30, 15), comb(32, 16))
