#!/usr/bin/env python3
"""Independent finite diagnostics for the divisor and smooth-part arguments.

No search bound here is used in the proof of the density theorem.
"""
from bisect import bisect_left, bisect_right
from itertools import product
from math import gcd, isqrt, prod
from fractions import Fraction
from random import Random


def trial_factor(n):
    f = {}
    q = 2
    while q*q <= n:
        while n % q == 0:
            f[q] = f.get(q, 0) + 1
            n //= q
        q += 1
    if n > 1:
        f[n] = f.get(n, 0) + 1
    return f


def divisors_from(f):
    return sorted(prod(q**e for q,e in zip(f, exponents))
                  for exponents in product(*(range(v+1) for v in f.values())))


def next_prime(n):
    n += 1
    while any(n % q == 0 for q in range(2, isqrt(n)+1)):
        n += 1
    return n


def interlock(A, B):
    # Consecutive gaps above 1 suffice for the literal strict definition.
    return all(bisect_left(B, y) > bisect_right(B, x)
               for x, y in zip(A[1:], A[2:])) and all(
        bisect_left(A, y) > bisect_right(A, x)
        for x, y in zip(B[1:], B[2:]))


def check_small_pairs(limit=700):
    D = [None] + [divisors_from(trial_factor(n)) for n in range(1, limit+1)]
    n_pairs = equal = unequal = 0
    for n in range(1, limit+1):
        A = D[n]
        if len(A) < 4:
            continue
        P = A[1]
        for m in range(1, limit+1):
            B = D[m]
            if not interlock(A, B):
                continue
            n_pairs += 1
            assert gcd(m,n) == 1
            assert abs(len(A)-len(B)) <= 1
            for x,y in zip(A[1:], A[2:]):
                assert bisect_left(B,y)-bisect_right(B,x) == 1
            if len(A) == len(B):
                equal += 1
                for a,c in zip(A[1:],A[3:]):
                    assert (P+1)*a < P*c
            else:
                unequal += 1
                correction = int(len(A)>len(B))
                for i,a in enumerate(A[1:],2):
                    assert bisect_right(B,a)+correction == i
    assert min(equal, unequal) > 0
    return n_pairs,equal,unequal


def check_smooth(seed=2026, samples=120):
    rng = Random(seed)
    cross = small = 0
    for _ in range(samples):
        f = {q:rng.randrange(1,5) for q in (2,3,5,7,11,13,17,19)
             if rng.random()<0.45}
        D = divisors_from(f)
        y = rng.randrange(2,21)
        z = y**3 + rng.randrange(1,8)
        f_y = {q:v for q,v in f.items() if q<=y}
        F = divisors_from(f_y)
        M = F[-1]
        assert [d for d in D if d<=y] == [d for d in F if d<=y]
        if M>=z:
            cross += 1
            assert sum(y<d<z for d in F)>=2
        if sum(y<d<z for d in D)<=1:
            small += 1
            assert M<z
            assert 0<=len(F)-bisect_right(D,y)<=1
        for yy in (y, y*2, 20, 100):
            if yy>=y:
                f_yy={q:v for q,v in f.items() if q<=yy}
                assert len(divisors_from(f_yy)) % len(F)==0
    assert min(cross,small)>0
    return cross,small


def check_large_gap():
    # Build n from factored data: using arbitrary-precision integers rather
    # than sieving giant divisor intervals. Primes individually certified by
    # trial division; R is chosen just beyond the threshold.
    cases=0
    for f in ({2:1,3:1},):
        A=divisors_from(f)
        a=A[-1]
        p=next_prime(a**3)
        R=next_prime((a*p)**3)
        F=divisors_from(f | {p:1,R:1})
        k=len(A)
        assert k>=4 and k%2==0 and len(F)%2==0
        assert F[k-1:k+1]==[a,p]
        assert F[2*k-1:2*k+1]==[a*p,R]
        assert p>a**3 and R>(a*p)**3
        assert (2*k-1)%(k-1)==1 and (2*k+1)%(k+1)!=0
        cases+=1
    return cases


def check_finite_model():
    # Four small primes, with valuation states 0,1,>=2, whose law is exact
    # modulo the product of their squares. Exhaust all residue classes.
    primes=(2,3,5,7)
    modulus=prod(q*q for q in primes)
    histogram={}
    for n in range(modulus):
        code=tuple(0 if n%q else 1 if n%(q*q) else 2 for q in primes)
        histogram[code]=histogram.get(code,0)+1
    def marginal(q,v):
        return Fraction(q-1,q**(v+1)) if v<2 else Fraction(1,q*q)
    for code in product(range(3),repeat=len(primes)):
        assert Fraction(histogram.get(code,0),modulus)==prod(
            marginal(q,v) for q,v in zip(primes,code))
    # Own-past bad = at least one exponent not exactly one among 2,3.
    # Block success = exactly one exponent-one among 5,7, other absent.
    def success(s):
        return s[2:]==(0,1) or s[2:]==(1,0)
    def bad(s):
        return s[:2]!=(1,1)
    ps=Fraction(sum(c for s,c in histogram.items() if success(s)),modulus)
    pb=Fraction(sum(c for s,c in histogram.items() if bad(s)),modulus)
    pbs=Fraction(sum(c for s,c in histogram.items() if bad(s) and success(s)),modulus)
    assert ps==prod(1-Fraction(1,q) for q in primes[2:])*sum(Fraction(1,q) for q in primes[2:])
    assert pbs==pb*ps
    return modulus,len(histogram)


def negative_control():
    # Mutant treating a divisor at an endpoint as lying in a strict
    # gap would accept identical prime-square divisor lists.
    A=[1,2,4]
    assert not interlock(A,A)
    assert bisect_right(A,4)-bisect_left(A,2)>0
    # Omitting the "+1" spill correction would falsely conclude
    # smooth count 2 here: 1,2 are small and 4 is just across.
    D=[1,2,4]
    assert bisect_right(D,2)==2 and len(D)==3


if __name__=="__main__":
    print("small interlocking pairs, equal/unequal:",check_small_pairs())
    print("smooth crossing / small-gap cases:",check_smooth())
    print("explicit double-gap factorization:",check_large_gap())
    print("CRT residue classes and valuation patterns:",check_finite_model())
    negative_control()
    print("negative controls passed")

