#!/usr/bin/env python3
"""Independent exact-rational checks of the Eberhart nonagon construction.

This does not replace the universal proof or its Lean formalization. It clips
polygons with rational arithmetic and checks all exact geometric constants,
plus a finite slope test and deliberate negative controls.
"""
from fractions import Fraction as F


def pt(a, b):
    return F(a), F(b)


def linear(p, a, b):
    return a * p[0] + b * p[1]


def det(p, q, r):
    return (q[0] - p[0]) * (r[1] - p[1]) - (q[1] - p[1]) * (r[0] - p[0])


def clean(poly):
    out = []
    for p in poly:
        if not out or p != out[-1]:
            out.append(p)
    if len(out) > 1 and out[0] == out[-1]:
        out.pop()
    return out


def clip(poly, a, b, c):
    """Clip a CCW polygon by a*x+b*y <= c, retaining exact boundary points."""
    if not poly:
        return []
    out = []
    for p, q in zip(poly, poly[1:] + poly[:1]):
        fp, fq = linear(p, a, b) - c, linear(q, a, b) - c
        if fp <= 0:
            out.append(p)
        if (fp < 0 < fq) or (fq < 0 < fp):
            v = fp / (fp - fq)
            out.append(tuple(x + v * (y - x) for x, y in zip(p, q)))
    return clean(out)


def intersect(poly, planes):
    for a, b, c in planes:
        poly = clip(poly, F(a), F(b), F(c))
    return poly


def area(poly):
    return abs(sum((p[0] * q[1] - p[1] * q[0]
                    for p, q in zip(poly, poly[1:] + poly[:1])), F(0))) / 2


def quadrant_areas(poly, t):
    # u=x+t*y and v=y-t*x. For each desired sign, clip with <=0.
    return tuple(area(intersect(poly, [(-su, -su*t, 0), (sv*t, -sv, 0)]))
                 for su, sv in ((1, 1), (-1, 1), (-1, -1), (1, -1)))


def cross_signature(t):
    # An unoriented line is represented by (a,b) with first nonzero coefficient 1.
    def normal(a,b):
        d = a if a != 0 else b
        return a/d,b/d
    return frozenset((normal(F(1),t), normal(-t,F(1))))


SQUARE = [pt(-12,-12), pt(12,-12), pt(12,12), pt(-12,12)]
COMMON_PLANES = [(1,-1,18),(-1,1,18),(-1,-1,18)]
OLD_PLANE = [(1,1,18)]
NEW_PLANES = [(7,2,90),(2,7,90)]
V = [pt(12,3),pt(10,10),pt(3,12),pt(-6,12),pt(-12,6),
     pt(-12,-6),pt(-6,-12),pt(6,-12),pt(12,-6)]
NORMALS = [(8,2),(9,9),(2,8),(-1,2),(-2,1),(-2,-1),(-1,-2),(1,-2),(2,-1)]
OLD_REMOVED_CLOSURE = [pt(12,6),pt(12,12),pt(6,12)]
NEW_REMOVED_CLOSURE = [pt(12,3),pt(12,12),pt(3,12),pt(10,10)]


def run():
    common = intersect(SQUARE, COMMON_PLANES)
    old = intersect(common, OLD_PLANE)
    new = intersect(common, NEW_PLANES)
    # Exact vertices, strict turning (hence none redundant), outward normals.
    assert len(new) == len(set(new)) == len(V) == 9
    assert set(new) == set(V)
    assert all(det(V[i],V[(i+1)%9],V[(i+2)%9]) > 0 for i in range(9))
    supporting_values = []
    for i, (a,b) in enumerate(NORMALS):
        scores = [linear(v,a,b) for v in V]
        assert all(scores[i] > scores[j] for j in range(9) if i != j)
        supporting_values.append(scores[i])
    assert area(SQUARE) == 576 and area(common) == 522
    assert area(old) == area(new) == 504
    assert area(OLD_REMOVED_CLOSURE) == area(NEW_REMOVED_CLOSURE) == 18
    assert area(common) - area(old) == area(common)-area(new) == 18
    assert set((-y,x) for x,y in old) == set(old)
    # Universal margin certificate (every vertex of the closed removed
    # regions lies in [3,12]^2, hence all points in their convex hulls do):
    # for |t|<1/4, u,v >= 3 - 12*|t| > 0.
    assert all(3 <= c <= 12 for poly in (OLD_REMOVED_CLOSURE,NEW_REMOVED_CLOSURE)
               for p in poly for c in p)
    assert 3-12*F(1,4) == 0
    # Rational test slopes densely cover the interval, including 0 and points
    # close to both endpoints. These are checks of exact area computation,
    # not a finite numerical proof of the open-interval claim.
    slopes = sorted({F(a,b) for b in range(1,61) for a in range(-b,b+1)
                     if abs(F(a,b)) < F(1,4)} | {F(249999,1000000), F(-249999,1000000)})
    assert len({cross_signature(t) for t in slopes}) == len(slopes)
    for t in slopes:
        assert quadrant_areas(old,t) == (F(126),)*4
        assert quadrant_areas(new,t) == (F(126),)*4
    # Negative controls ensure an incorrect cut, vertex, and out-of-range
    # assertion are detected rather than accepted by the independent checks.
    mutant = intersect(common, [(7,2,91),(2,7,91)])
    assert area(mutant) != 504
    mutant_q = quadrant_areas(mutant,F(0))
    assert len(set(mutant_q)) > 1
    bad_vertices = V.copy(); bad_vertices[1] = pt(10,9)
    assert set(bad_vertices) != set(new) and area(bad_vertices) != area(new)
    outside = quadrant_areas(new,F(1,2))
    assert len(set(outside)) > 1
    print('strict_turns:', [det(V[i],V[(i+1)%9],V[(i+2)%9]) for i in range(9)])
    print('nine_support_values:', supporting_values)
    print('areas:', area(SQUARE), area(common), area(old), area(new), area(OLD_REMOVED_CLOSURE), area(NEW_REMOVED_CLOSURE))
    print('exact_rational_crosses_tested:', len(slopes))
    print('all_four_areas_for_every_test:', 126)
    print('negative_control_shifted_plane:', mutant_q)
    print('negative_control_moved_vertex_area:', area(bad_vertices))
    print('negative_control_outside_interval_t_1_2:', outside)
    print('PASS')


if __name__ == '__main__':
    run()
