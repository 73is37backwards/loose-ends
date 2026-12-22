#!/usr/bin/env python3
"""Independent finite diagnostics for dyadic divisor occupancy continuity.

All synthetic interval operations use exact rationals. The numerical Fourier
check is illustrative only; the mathematical argument is not an enumeration.
"""
from fractions import Fraction as F
from itertools import combinations, product
from math import comb, cos, log, pi, sin


def union_length(centers, width=F(1)):
    """Measure of union of [x, x+width), exact on rational inputs."""
    xs = sorted(set(centers))
    if not xs:
        return F(0)
    return width + sum(min(width, y-x) for x,y in zip(xs,xs[1:]))


def intersection_length(X,Y,width=F(1)):
    return union_length(X,width)+union_length(Y,width)-union_length(set(X)|set(Y),width)


def sumset(S,T):
    return {a+b for a in S for b in T}


def phase_mean(X):
    """Integrate count of occupied integer floor bins over [0,1)."""
    X=set(X)
    boundaries=sorted({F(0),F(1)}|{(-x)%1 for x in X})
    return sum((b-a)*len({(x+(a+b)/2).__floor__() for x in X})
               for a,b in zip(boundaries,boundaries[1:]))


def test_geometry():
    bases=[set(s) for k in (1,2,3) for s in combinations(map(lambda n:F(n,4),range(12)),k)]
    phase=scale=mono=overlap=0
    tails=[{F(0)},{F(0),F(1,2)},{F(0),F(5,4)},{F(0),F(1,4),F(2)}]
    for S in bases:
        L=union_length(S)
        assert phase_mean(S)==L
        phase+=1
        for d in (F(1,4),F(1,2),F(3,4),F(1)):
            assert union_length(S,d)>=d*L
            scale+=1
        for t in (F(1,2),F(1),F(7,4)):
            av=[union_length(sumset(S,{i*t for i in range(k)}))/k for k in range(1,6)]
            assert all(b<=a for a,b in zip(av,av[1:]))
            mono+=1
            shifted={a+t for a in S}
            if intersection_length(S,shifted)==0:
                continue
            # Find one explicit interval common to a member of both unions.
            d=max(min(a+1,b+1)-max(a,b) for a,b in product(S,shifted))
            if d<=0:
                continue
            for R in tails:
                X=sumset(S,R)
                Y={a+t for a in X}
                loss=intersection_length(X,Y)
                assert loss>=d*union_length(R)
                overlap+=1
    # Deliberately wrong reverse width scaling is rejected on a dense union.
    X={F(0),F(1,2)}
    assert union_length(X,F(1,2))>F(1,2)*union_length(X)
    # Strict overlap is not automatic: translations by a large amount disjoint.
    assert intersection_length({F(0)},{F(3)})==0
    return phase,scale,mono,overlap


def test_prime_model():
    ps=(2,3,5,7,11)
    all_configs=list(product(*(range(p) for p in ps)))
    N=len(all_configs)
    by_set={}
    for x in all_configs:
        s=tuple(p for p,r in zip(ps,x) if r==0)
        by_set[s]=by_set.get(s,0)+1
    P0=F(1)
    for p in ps:
        P0*=F(p-1,p)
    for r in range(len(ps)+1):
        for S in combinations(ps,r):
            expected=P0
            for p in S:
                expected/=p-1
            assert F(by_set.get(S,0),N)==expected
    for p,q in combinations(ps,2):
        assert F(by_set[(p,q)],N)==P0/((p-1)*(q-1))
    # Negative control: incorrect weight 1/(pq) omits all unselected coordinates.
    p,q=ps[:2]
    assert F(by_set[(p,q)],N)!=F(1,p*q)
    return N,len(by_set),comb(len(ps),2)


def test_ratio_char():
    # Selected sign measure equals the product of the real local factors;
    # all sign sums are checked for finite test subsets.
    ps=(2,3,5,7,11)
    count=0
    for r in range(len(ps)+1):
        for S in combinations(ps,r):
            shifts=[sum(s*log(p) for s,p in zip(z,S))
                    for z in product((-1,0,1),repeat=r)]
            assert max(abs(x) for x in shifts)<=sum(log(p) for p in S)+1e-12
            for theta in (0,.125,.5,1.0,2.25):
                estimate=sum(cos(theta*x) for x in shifts)/len(shifts)
                exact=1.0
                for p in S:
                    exact*=(1+2*cos(theta*log(p)))/3
                assert abs(estimate-exact)<1e-12
                count+=1
    return count


def test_antichain():
    for m in range(1,11):
        n=2*m
        level=comb(n,m)
        rate=F(level,2**n)
        assert (m+1)*rate**2<=1
    # If monotonicity is not strict, the whole cube can be one level.
    assert F(1)>F(comb(6,3),2**6)

if __name__=="__main__":
    print("phase/width/monotonicity/overlap cases",test_geometry())
    print("exact prime configurations/subsets/pairs",test_prime_model())
    print("finite characteristic checks",test_ratio_char())
    test_antichain()
    print("negative controls passed")
