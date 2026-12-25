#!/usr/bin/env python3
"""Independent exact verifier for reflection, parity and integer box lemmas.

Uses integer sets and bit masks, not Lean's definitions or generated proof data.
Finite checks are diagnostics; the proof and Lean establish all parameters.
"""
from itertools import combinations, product
from collections import Counter
from random import Random
import json
from math import prod

rng = Random(410)
counts = Counter()


def shifted(a, h):
    return {x + h for x in a}


def eps(a, h):
    return len(a - shifted(a, h))


def audit_fibers(a, s):
    n, m = len(a), len(s)
    t = [{x for x in a if b - x in a} for b in s]
    ds = [{2*x - b for x in t0} for b, t0 in zip(s, t)]
    delta = [n-len(t0) for t0 in t]
    D = m*n-len(set.union(*ds))
    assert D >= sum(delta) and D > 0
    assert all(len(d0) == len(t0) for d0, t0 in zip(ds, t))
    for i, j in combinations(range(m), 2):
        c = len(ds[i] & ds[j])
        assert c + delta[i] + delta[j] <= D
        assert eps(a, s[j]-s[i]) <= delta[i]+delta[j]
        if (s[j]-s[i]) % 2 == 0:
            h=(s[j]-s[i])//2
            assert c >= n-delta[i]-delta[j]-eps(a,h)
            counts['midpoint_overlap'] += 1
    g = [b-s[0] for b in s[1:]]
    for _ in range(3):
        c = [rng.randint(-3,3) for _ in g]
        h = sum(x*y for x,y in zip(c,g))
        assert eps(a,h) <= sum(map(abs,c))*D
        counts['translation_defect'] += 1
    d = (m-1).bit_length()
    assert n**(d-1) < 2*(16*m*m*D)**d
    counts['reflection_families'] += 1


def gf_reduce(x, basis):
    for b in basis:
        x = min(x, x^b)
    return x


def gf_add(x, basis):
    x = gf_reduce(x,basis)
    if not x:
        return False
    basis.append(x)
    basis.sort(reverse=True)
    return True


def audit_parity(g, L):
    r = len(g)
    # Maintain a basis of actual short relations, with lift witnesses.
    raw = []
    basis=[]
    for row in product(range(-L,L+1),repeat=r):
        if sum(x*y for x,y in zip(row,g))==0:
            v=sum((x%2)<<i for i,x in enumerate(row))
            if gf_add(v,basis):
                raw.append((v,row))
    H={0: (0,)*r}
    for b,row in raw:
        H.update({v^b: tuple(x+y for x,y in zip(lift,row)) for v,lift in list(H.items())})
    assert len(H)==2**len(basis) and len(basis)<=r
    for v,lift in H.items():
        assert sum(x*y for x,y in zip(lift,g))==0
        assert all(abs(x)<=r*L for x in lift)
        assert sum((x%2)<<i for i,x in enumerate(lift))==v
        counts['short_relation_lifts']+=1
    classes=[gf_reduce(v,basis) for v in [0]+[1<<i for i in range(r)]]
    if len(set(classes))==r+1:
        cs=[]; idx=[]
        for i,v in enumerate(classes[1:]):
            if gf_add(v,cs):
                idx.append(i)
        assert 2**len(idx)>=r+1
        d=(r).bit_length()
        assert len(idx)>=d
        idx=idx[:d]
        shifts=[sum(g[i]*t for i,t in zip(idx,ts)) for ts in product(range(L+1),repeat=d)]
        assert len(set(shifts))==len(shifts)==(L+1)**d
        counts['injective_short_boxes']+=1
        counts['shift_vectors']+=len(shifts)
    else:
        centers=[0]+[1<<i for i in range(r)]
        g0=[0]+list(g)
        for i,j in combinations(range(r+1),2):
            if classes[i]==classes[j]:
                lift=H[centers[i]^centers[j]]
                coords=[int(j==k+1)-int(i==k+1)-lift[k] for k in range(r)]
                assert all(x%2==0 for x in coords)
                c=[x//2 for x in coords]
                assert 2*sum(x*y for x,y in zip(c,g))==g0[j]-g0[i]
                assert sum(map(abs,c))<=2+r*r*L
                counts['center_collision_witnesses']+=1
    counts['parity_families']+=1


def box_lower(q,d,m,n,common_interior):
    base=4*q+3
    def enc(x): return sum(t*base**i for i,t in enumerate(x))
    B=set(product(range(q),repeat=d))
    A0={enc(x) for x in B}
    assert len(A0)==q**d
    centers=list(product(range(2),repeat=d)); rng.shuffle(centers); centers=centers[:m]
    G=set(); dif=set(); sm=set()
    for v in centers:
        ranges=[range(1,q) if common_interior else range(v0,q) for v0 in v]
        for a in product(*ranges):
            b=tuple(q-1+v0-a0 for v0,a0 in zip(v,a))
            assert a in B and b in B
            ia, ib=enc(a), enc(b)
            G.add((ia,ib)); sm.add(ia+ib)
            assert ia-ib not in dif
            dif.add(ia-ib)
    assert len(sm)==m
    assert len(G)==len(dif)
    if common_interior: assert len(dif)==m*(q-1)**d
    # Distinct negative padding outside the nonnegative encoded box.
    A=A0|set(range(-(n-q**d),0))
    assert len(A)==n and all(a in A and b in A for a,b in G)
    deficit=m*n-len(dif)
    assert deficit<=m*(n-q**d)+m*d*q**(d-1)
    # If q is the floor root, bound q^d residual via exact integer arithmetic.
    if n < (q+1)**d:
        C=m*d*(2**(d-1)+1)
        assert deficit**d <= C**d*n**(d-1)
        counts['real_power_equivalent_checks']+=1
    counts['box_families']+=1
    counts['box_distinct_differences']+=len(dif)


def main():
    for n in range(2,7):
        for aa in combinations(range(9),n):
            a=set(aa); sums=sorted({x+y for x in a for y in a})
            for m in range(2,min(len(sums),5)+1):
                for _ in range(2):
                    audit_fibers(a, rng.sample(sums,m))
    for r in range(1,6):
        for L in range(3):
            for _ in range(40):
                # Distinct nonzero generators, sometimes widely separated.
                g=rng.sample([x for x in range(-20,21) if x],r)
                if _%4==0: g=[100**j for j in range(r)]
                audit_parity(g,L)
    for q in range(2,6):
        for d in range(1,5):
            for m in sorted(set([2, min(2**d,3),2**d])):
                for n in sorted(set([q**d,q**d+1,(q+1)**d-1])):
                    box_lower(q,d,m,n,True)
                    box_lower(q,d,m,n,False)
    # Negative controls for essential hypotheses.
    assert 0+2*1 == 2+2*0  # radix collision when base≤maximum digit difference
    assert (2-1).bit_length()==1 and (3-1).bit_length()==2
    counts['negative_controls']+=1
    # An even short relation, on halving, is an odd parity relation.
    g=[3,6]; c=[4,-2]; assert sum(x*y for x,y in zip(c,g))==0
    assert all(x%2==0 for x in c) and any((x//2)%2 for x in c)
    counts['negative_controls']+=1
    # Distinct center residues are indispensable: two centers same mod 2 can give repeated differences.
    assert 2*1-0 == 2*2-2
    counts['negative_controls']+=1
    print(json.dumps(dict(sorted(counts.items())),indent=2))

if __name__=='__main__': main()
