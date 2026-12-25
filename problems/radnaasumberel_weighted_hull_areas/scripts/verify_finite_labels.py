#!/usr/bin/env python3
"""Independent exact sanity checks for planar labeled support reduction.
All geometry is done with Python Fractions and a monotone-chain hull; no Lean
implementation or floating-point hull/LP is used. Complements universal Lean proofs.
"""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, product, combinations_with_replacement
from math import comb
import random


def det(a,b,c):
    return (b[0]-a[0])*(c[1]-a[1])-(b[1]-a[1])*(c[0]-a[0])


def hull(points):
    s=sorted(set(points))
    if len(s)<2:return s
    def chain(xs):
        c=[]
        for p in xs:
            while len(c)>=2 and det(c[-2],c[-1],p)<=0:c.pop()
            c.append(p)
        return c
    return chain(s)[:-1]+chain(reversed(s))[:-1]


def area2(points):
    h=hull(points)
    if len(h)<3:return Q(0)
    return abs(sum(x[0]*y[1]-x[1]*y[0] for x,y in zip(h,h[1:]+h[:1])))


def subsets(n,k):return combinations(range(n),k)


def balanced(n): return n//3,(n+1)//3,(n+2)//3


def choose(n,k):return comb(n,k) if 0<=k<=n else 0


def hit_formula(a,b,c,k):
    if k==0:return 0
    return choose(a+b+c,k)-choose(a+b,k)-choose(a+c,k)-choose(b+c,k)+choose(a,k)+choose(b,k)+choose(c,k)


def hit_count(colors,k):
    return sum(len({colors[i] for i in S})==3 for S in subsets(len(colors),k))


def colorings(n):
    # color names irrelevant; enumerate each partition into <=3 groups once.
    if n==0:
        yield ();return
    def rec(c,m):
        if len(c)==n:
            yield tuple(c); return
        for x in range(min(2,m+1)+1):
            yield from rec(c+[x],max(m,x))
    yield from rec([0],0)


def verify_unweighted(p,C):
    n=len(p); A=area2(p); a,b,c=balanced(n)
    for k in range(n+2):
        H=hit_formula(a,b,c,k)
        As=[area2(p[i] for i in S) for S in subsets(n,k)]
        assert 0<=H<=choose(n,k)
        assert all(0<=v<=A for v in As)
        assert sum(As)<=H*A
        C['unweighted_inequalities']+=1
        if A:
            Ts=[Q(v,A) for v in As]
            # Increasing convex tests, including a nonzero constant term.
            for f in (lambda x:x*x, lambda x:max(Q(0),x-Q(1,2)),lambda x:1+x*x*x):
                assert sum(f(v) for v in Ts)<=H*f(Q(1))+(len(Ts)-H)*f(Q(0))
                C['convex_order_inequalities']+=1
        if k==3:
            # Compare original unordered sum with ordered sum, allowing repeated
            # indices and repeated label positions independently.
            ordered=sum(abs(det(p[i],p[j],p[l])) for i,j,l in product(range(n),repeat=3))
            assert ordered==6*sum(As)
            C['ordered_unordered_checks']+=1


def objective(p,weights):return sum(w*area2(p[i] for i in S) for S,w in weights.items())


def move(p,b,z):return tuple(z if v==b else v for v in p)


def reduce(p,weights,C):
    p=tuple((Q(a),Q(b)) for a,b in p)
    A=area2(p); value=objective(p,weights)
    while len(set(p))>3:
        S=set(p); H=hull(S)
        redundant=S-set(H)
        if not redundant:
            # CCW hull neighbors. Normalized coordinates B=0,A=(1,0),C=(0,1).
            b=H[0]; a=H[-1]; c=H[1]; den=det(b,a,c)
            assert den
            T=[q for q in H if q not in (a,b,c)]
            coords=[(Q(det(b,q,c),den), Q(det(b,a,q),den)) for q in T]
            assert all(x>0 and y>0 and x+y>1 for x,y in coords)
            lo=max(-x/(x+y-1) for x,y in coords)
            hi=min(y/(x+y-1) for x,y in coords)
            assert lo<0<hi
            endpoints=[(b[0]+t*(a[0]-c[0]),b[1]+t*(a[1]-c[1])) for t in (lo,hi)]
            candidates=[move(p,b,z) for z in endpoints]
            for q in candidates:
                assert area2(q)==A
                assert len(set(q))==len(S)
                assert set(q)-set(hull(q))
                C['exact_slide_endpoints']+=1
            p=max(candidates,key=lambda q:objective(q,weights))
            assert objective(p,weights)>=value
            value=objective(p,weights)
            S=set(p);redundant=S-set(hull(S))
            assert redundant
        b=min(redundant)
        candidates=[move(p,b,z) for z in S if z!=b]
        q=max(candidates,key=lambda r:objective(r,weights))
        assert area2(q)==A
        assert len(set(q))==len(S)-1
        assert objective(q,weights)>=value
        C['exact_redundant_collapses']+=1
        p=q;value=objective(q,weights)
    return p


def verify_weighted(p,weights,C):
    n=len(p); A=area2(p); v=objective(p,weights)
    vals=[sum(w for S,w in weights.items() if len({r[i] for i in S})==3) for r in colorings(n)]
    assert v<=max(vals)*A
    C['weighted_mixed_inequalities']+=1
    q=reduce(p,weights,C)
    assert len(set(q))<=3 and area2(q)==A and objective(q,weights)>=v
    C['constructive_reductions']+=1
    # The exact reduced objective is the weight of all hitting subsets times A.
    assert objective(q,weights)==A*sum(w for S,w in weights.items() if len({q[i] for i in S})==3)
    C['reduced_value_identities']+=1


def main():
    C=Counter();grid=tuple(product(range(3),repeat=2))
    for n in range(10):
        for p in combinations(grid,n):verify_unweighted(p,C)
    # Full partition counting and balancing; all small sizes incl 0.
    for n in range(10):
        parts=balanced(n)
        for a in range(n+1):
            for b in range(n-a+1):
                c=n-a-b;colors=(0,)*a+(1,)*b+(2,)*c
                for k in range(n+2):
                    H=hit_formula(a,b,c,k)
                    assert H==hit_count(colors,k)
                    assert H<=hit_formula(*parts,k)
                    C['exact_partition_counts']+=1
    rng=random.Random(20261225)
    # Duplicated labels, nonconvex supports, zero/positive hull area and mixed k.
    for n in range(3,10):
        allS=[s for k in range(n+1) for s in subsets(n,k)]
        for _ in range(20):
            p=tuple(rng.choice(grid) for i in range(n))
            verify_unweighted(p,C)
            weights={S:rng.randrange(6) for S in rng.sample(allS,min(24,len(allS)))}
            verify_weighted(p,weights,C)
    # Negative controls for cardinality and literal area conventions.
    p=((0,0),(1,0),(1,0),(0,1),(0,1))
    assert area2(p)==1 and sum(area2(p[i] for i in S) for S in subsets(5,3))==4
    assert hit_formula(1,1,3,3)==3<4
    assert hit_formula(2,2,2,1)==0 and choose(6,1)-3*choose(4,1)!=0
    square=((0,0),(0,1),(1,0),(1,1))
    assert area2(move(square,(0,0),(-2,2)))!=area2(square)
    assert sum(abs(det(p[i],p[j],p[l])) for i,j,l in product(range(5),repeat=3))==24!=4
    C['negative_controls']=4
    for k,v in sorted(C.items()):print(f'{k}: {v}')

if __name__=='__main__':main()
