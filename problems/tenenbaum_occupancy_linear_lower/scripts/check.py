#!/usr/bin/env python3
"""Finite exact likelihood / stopping diagnostics, not the limiting proof."""
from fractions import Fraction as F
from itertools import product
from math import prod

def mass(mask,qs):
    return prod((q if v else 1-q) for v,q in zip(mask,qs))

def check():
    ps=[2,3,5,7,11,13,17,19]
    p=[F(1,x) for x in ps]
    q=[F(2,x+1) for x in ps]
    masks=list(product((0,1),repeat=len(ps)))
    assert sum(mass(m,p) for m in masks)==1
    assert sum(mass(m,q) for m in masks)==1
    rn=prod(1+F(1,x) for x in ps)
    for m in masks:
        assert mass(m,p)/mass(m,q)==rn/2**sum(m)
    cuts=[1,3,5,8]
    thresholds=[F(2),F(4),F(8)]
    events=0
    for B in thresholds:
        # Exact artificial grid. Its purpose is testing stopping-event
        # partition and prefix likelihood, not demonstrating asymptotics.
        buckets={}
        for m in masks:
            j=next((k for k,end in enumerate(cuts) if F(2**sum(m[:end]),2**k)>=B),None)
            if j is not None:
                key=(j,m[:cuts[j]])
                buckets.setdefault(key,[]).append(m)
        all_seen=set()
        for (j,a),fiber in buckets.items():
            n=len(a)
            assert all(m not in all_seen for m in fiber)
            all_seen.update(fiber)
            assert sum(mass(m,p) for m in fiber)==mass(a,p[:n])
            assert sum(mass(m,q) for m in fiber)==mass(a,q[:n])
            assert mass(a,p[:n])/mass(a,q[:n])==prod(1+F(1,x) for x in ps[:n])/2**sum(a)
            events+=1
        assert sum(sum(mass(m,p) for m in f) for f in buckets.values())==sum(mass(m,p) for m in all_seen)
    # Mutant: inverse RN ratio should fail even on the empty mask.
    assert mass((0,)*len(ps),p)/mass((0,)*len(ps),q)!=1/rn
    return len(masks),events

if __name__=='__main__':
    print("exact masks and stopped prefix cells",check())
    print("negative control passed")
