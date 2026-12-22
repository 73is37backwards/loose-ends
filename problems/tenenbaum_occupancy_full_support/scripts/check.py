#!/usr/bin/env python3
"""Independent finite diagnostics: exact rational interval geometry."""
from fractions import Fraction as Q
from itertools import combinations
from math import log2

def length(S,w=Q(1)):
    s=sorted(set(S))
    return (w+sum(min(w,b-a) for a,b in zip(s,s[1:]))) if s else Q(0)

def sumset(S,T):
    return {a+b for a in S for b in T}

def test_blends():
    xs=[Q(i,3) for i in range(10)]
    families=[set(c) for k in (1,2,3) for c in combinations(xs,k)]
    count=0
    for C in families:
        # shift to start at zero for the lower bound
        C={x-min(C) for x in C}
        w=max(C)+1
        for T in families:
            P=sumset(C,T)
            for s in (Q(1,2),Q(1),Q(2)):
                assert s*length(P,s) <= length(C,s)*length(T,s)
                count+=1
            assert length(P) >= length(C)*(length(T,2*w)/w-len(T))
            count+=1
    return count

def test_two_prime_geometry():
    cases=0
    for k in range(1,12):
        for d in (Q(1,13),Q(1,3),Q(1,2),Q(9,10),Q(1)):
            for margin in (Q(1,7),Q(3),Q(20)):
                a=k*d+1+margin
                C={i*a+j*(a+d) for i in range(k+1) for j in range(k+1)}
                assert len(C)==(k+1)**2
                assert length(C)==(2*k+1)+k*k*d
                cases+=1
    # Negative control: overlapping groups when separation fails.
    k,d,a=3,Q(1,2),Q(1,2)
    C={i*a+j*(a+d) for i in range(k+1) for j in range(k+1)}
    assert len(C)<(k+1)**2 or length(C)!=(2*k+1)+k*k*d
    return cases

def test_real_cores():
    cases=0
    for p,q in ((101,103),(101,127),(1009,1013),(1009,1151),(10007,13001)):
        a,b=log2(p),log2(q)
        d=b-a
        for k in range(1,10):
            if 0<d<1 and a>k*d+1:
                C={i*a+j*b for i in range(k+1) for j in range(k+1)}
                if len(C)!=(k+1)**2: continue
                assert abs(float(length(C))-(2*k+1+k*k*d))<1e-10
                cases+=1
    return cases

if __name__=='__main__':
    print("exact blend inequalities",test_blends())
    print("exact two-generator configurations",test_two_prime_geometry())
    print("numeric prime-power instances",test_real_cores())
    print("negative controls passed")
