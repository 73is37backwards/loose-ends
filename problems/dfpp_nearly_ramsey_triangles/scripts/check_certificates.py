"""Independently verify the three finite checks for nearly-Ramsey triangles.

Run with Python 3 (no dependencies). Expected: denominators 21,687, four
sporadic failures; 96 normal directions (12 exceptional and 84 good);
all 4,288 wildcard-vertex colourings across the four regular polygons.
"""

from fractions import Fraction as F
from itertools import combinations, product
from math import gcd


EXCEPTIONS = [(1, 2, 4, 7), (1, 2, 5, 8), (1, 2, 9, 12), (2, 3, 7, 12)]


def bounded_denominators():
    checked = 0
    exceptions = []
    for q in range(3, 99):
        for a in range(1, q // 3 + 1):
            for b in range(a, (q - a) // 2 + 1):
                c = q - a - b
                if gcd(gcd(a, b), q) != 1 or 2 * c == q:
                    continue
                checked += 1
                if not any(all(0 < 2 * (t * z % q) < q for z in (a, b, c))
                           for t in range(1, q)):
                    exceptions.append((a, b, c, q))
    assert checked == 21687
    assert exceptions == EXCEPTIONS
    return checked


def normal_directions():
    vertices = [(F(1, 2), F(0)), (F(0), F(1, 2)), (F(1, 2), F(1, 2))]
    directions = {(m, n) for m, n in product(range(-5, 6), repeat=2)
                  if 0 < m * m + n * n <= 29}
    exceptional = {(s * m, s * n) for s in (-1, 1)
                   for m, n in ((0, 1), (0, 2), (1, 0), (2, 0), (1, 1), (2, 2))}
    assert len(directions) == 96 and len(exceptional) == 12
    good = 0
    for m, n in sorted(directions):
        h = [m * x + n * y for x, y in vertices]
        if (m, n) in exceptional:
            assert not any(min(h) < j < max(h) for j in range(-10, 11))
            continue
        for j in range(-10, 11):
            ends = set()
            for index in range(3):
                other = (index + 1) % 3
                if h[index] == h[other]:
                    continue
                t = (j - h[index]) / (h[other] - h[index])
                if 0 <= t <= 1:
                    ends.add(tuple((1 - t) * v + t * w
                                   for v, w in zip(vertices[index], vertices[other])))
            if len(ends) != 2:
                continue
            u, v = ends
            x, y = ((a + b) / 2 for a, b in zip(u, v))
            if (x + F(abs(n), 198) < F(9, 20)
                    and y + F(abs(m), 198) < F(9, 20)
                    and x + y - F(abs(n - m), 198) > F(11, 20)):
                good += 1
                break
        else:
            raise AssertionError(f"No valid section found for normal {(m, n)}")
    assert good == 84
    return len(directions), good


def positive_polygons():
    checked = 0
    for a, b, c, q in EXCEPTIONS:
        triangles = [tuple(x for x in (i, j, k) if x != 0)
                     for i, j, k in combinations(range(q), 3)
                     if sorted((j - i, k - j, q + i - k)) == [a, b, c]]
        assert len(triangles) == 2 * q
        for mask in range(1 << (q - 1)):
            def colour(v):
                return (mask >> (v - 1)) & 1
            assert any(all(colour(v) == colour(t[0]) for v in t) for t in triangles)
            checked += 1
    assert checked == 4288
    return checked


if __name__ == "__main__":
    print(f"Bounded denominators: {bounded_denominators()} primitive triples, four failures.")
    directions, good = normal_directions()
    print(f"Normal directions: {directions}, with {good} good sections and 12 exceptions.")
    print(f"Positive polygons: {positive_polygons()} colourings, no failures.")
