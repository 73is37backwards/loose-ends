#!/usr/bin/env python3
"""Independent arithmetic and envelope diagnostics (integer powers exact)."""
from fractions import Fraction as F
from math import isqrt, log, exp

def divisors(n):
    a=set()
    for d in range(1,isqrt(n)+1):
        if n%d==0: a.update((d,n//d))
    return sorted(a)

def deficit(n,r):
    d=divisors(n)
    return 1-sum((F(a,b)**r for a,b in zip(d,d[1:])),F(0))/len(d)

def numerical_deficit(n,r):
    d=divisors(n)
    return 1-sum((a/b)**r for a,b in zip(d,d[1:]))/len(d)

def integral_identity(n,r):
    d=divisors(n)
    # Exact mass of one-sided envelope on each interval and the last ray,
    # after multiplying by r.
    res=1+sum((1-F(a,b)**r for a,b in zip(d,d[1:])),F(0))
    return res/len(d)

def check():
    count=[0,0,0]
    for n in range(1,151):
        for r in (1,2,3,7):
            q=deficit(n,r)
            assert q==integral_identity(n,r)
            assert 0<q<=1
            count[0]+=1
            for p in (2,3,5,7,11):
                assert deficit(n*p,r)<=q
                count[1]+=1
                if n%p:
                    assert deficit(n*p,r)<=(1-F(1,2*p**r))*q
                    count[2]+=1
    # More demanding, noninteger rates; independent floating diagnosis only.
    numeric=0
    for n in range(1,80):
        for r in (0.1,0.5,1.3,4.7):
            q=numerical_deficit(n,r)
            for p in (2,3,5,7):
                if n%p:
                    assert numerical_deficit(n*p,r)<=(1-p**(-r)/2)*q+1e-12
                    numeric+=1
    # Mutant: replacing the factor p^(-r)/2 by p^(-r) is false for n=1.
    assert deficit(2,1)>(1-F(1,2))*deficit(1,1)
    return count,numeric

if __name__=='__main__':
    print("exact identity, monotonicity, strict insertion",check())
    print("negative control passed")
