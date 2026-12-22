"""Finite regression of the infinite-family formula and equality classification."""
from itertools import combinations

def image(A, r):
    F = {x + 2*y + 5*z for x in A for y in A for z in A}
    for _ in range(r):
        F = {a + 2*b for a in A for b in F}
    return F

for r in range(5):
    U = 9*(2**r) - 1
    assert 4*2**r not in image([0,1], r)
    for k in range(3,7):
        assert image(range(k), r) == set(range(U*(k-1)+1))
        for A in combinations(range(11), k):
            is_ap = len({b-a for a,b in zip(A,A[1:])}) == 1
            count = len(image(A, r))
            assert count >= U*(k-1)+1
            assert (count == U*(k-1)+1) == is_ap
    print("r =", r, "passed")
