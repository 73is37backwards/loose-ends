#!/usr/bin/env python3
"""Independent exact check of the explicit family, not a proof of the theorem."""
from itertools import combinations
from math import comb
from random import Random

def gaps(h,m,B):
    return (set(range(1,h+1))-{m})|{2*h,2*h-m}|set(B)

def check(h,m,B,k):
    G=gaps(h,m,B)
    S=[x for x in range(1,2*h+1) if x not in G]
    assert len(G)==h+k-2 and max(G)==2*h and min(S)==m
    assert sorted(G,reverse=True)[k-1]==h and 2*h in G
    assert m<=h-1
    assert all(x+y not in G for x in S for y in S)
    assert G-set(range(1,h+1))-{2*h,2*h-m}==set(B)
    return tuple(sorted(G))

n=0
for h in range(4,51):
    pool=[b for b in range(h+1,2*h) if 13*h<10*b<14*h]
    for k in range(3,min(7,len(pool)+3)+1):
        mlist=[m for m in range(1,h) if 3*h<4*m]
        outputs={check(h,m,B,k) for m in mlist for B in combinations(pool,k-3)}
        assert len(outputs)==len(mlist)*comb(len(pool),k-3)
        n+=len(outputs)
rng=Random(261226281)
for _ in range(300):
    h=rng.randrange(50,350)
    pool=[b for b in range(h+1,2*h) if 13*h<10*b<14*h]
    k=rng.randrange(3,min(20,len(pool)+3)+1)
    m=rng.randrange(3*h//4+1,h)
    check(h,m,rng.sample(pool,k-3),k)
print(f"Verified {n} distinct exhaustive-family members (h=4..50, k<=7) and 300 deterministic large cases.")
print("Example genus 10, k=4, gaps:",sorted(gaps(8,7,[11])))
