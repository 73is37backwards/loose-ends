"""Finite construction of a maximal GD set containing V_p.

Input p is prime. Each candidate is a multiplicative subgroup of F_p*, and
all subgroups occur as roots of X^d-1 for d dividing p-1 (Lagrange's theorem
and the polynomial root bound). A maximal-cardinality sum-free candidate
is inclusion-maximal. Its positive-integer inverse image is maximal GD.
"""
from math import isqrt

def is_prime(p):
    return p >= 2 and all(p % q for q in range(2, isqrt(p)+1))

def divisors(n):
    return sorted({d for q in range(1,isqrt(n)+1) if n%q==0
                   for d in (q,n//q)})

def sum_free(H,p):
    return all((1-x)%p not in H for x in H)

def construct(p):
    if not is_prime(p):
        raise ValueError("p must be prime")
    candidates = []
    for d in divisors(p-1):
        H = frozenset(a for a in range(1,p) if pow(a,d,p)==1)
        if sum_free(H,p):
            candidates.append(H)
    return max(candidates,key=lambda H:(len(H),tuple(sorted(H))))

def verify(p,H):
    assert 1 in H and 0 not in H
    assert all(x*y%p in H for x in H for y in H)
    assert all((x+y)%p not in H for x in H for y in H)
    # Independent exhaustive enumeration by cyclic subgroups.
    for a in range(1,p):
        K={1}
        b=a
        while b != 1:
            K.add(b)
            b=b*a%p
        if all((x+y)%p not in K for x in K for y in K):
            assert len(K) <= len(H)

if __name__ == "__main__":
    for p in (p for p in range(2,200) if is_prime(p)):
        H=construct(p)
        verify(p,H)
        if p in (2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,97,101):
            print(p, sorted(H))
    print("All primes <200 independently checked.")
