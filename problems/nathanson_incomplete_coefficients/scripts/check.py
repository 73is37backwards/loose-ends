"""Independent finite triple checks for the form x+2y+5z."""
from itertools import product
from math import gcd

def f(A):
    return {x + 2*y + 5*z for x,y,z in product(A, repeat=3)}

assert f([0,1]) == {0,1,2,3,5,6,7,8}
assert f([0,1,2]) == set(range(17))
print("b :", "values for a=1,...,b-1 (AP marked '-')")
for b in range(2,9):
    row = []
    for a in range(1,b):
        if b == 2*a:
            assert len(f([0,a,b])) == 17
            row.append("-")
        else:
            c = len(f([0,a,b]))
            assert c >= 21
            row.append(str(c))
    print(b, " ".join(row))

# Separate finite regression on larger primitive triples. Not used in proof.
for b in range(9,201):
    for a in range(1,b):
        if gcd(a,b)==1:
            assert len(f([0,a,b])) == 27
print("All finite checks passed.")
