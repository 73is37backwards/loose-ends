#!/usr/bin/env python3
"""Finite exact diagnostics for prime occupation, not evidence for the limit.

Small, deliberately sparse prime sets let us enumerate every mask with exact
rational probabilities and cross-check the joint-event and factorial-moment
formulas independently. The tested windows have no endpoints at selected primes.
"""
from fractions import Fraction as F
from itertools import product, combinations
from math import log, comb, factorial

P = (2, 3, 5, 17, 29, 53, 101, 401, 1613, 1621, 2003, 10007)
assert all(p > 1 and all(p % q for q in range(2, int(p**.5)+1)) for p in P)

def window(p, k):
    return k < log(log(p)) < k+1

def mask_law():
    for bits in product((False, True), repeat=len(P)):
        chosen = tuple(p for p,b in zip(P,bits) if b)
        mass = F(1)
        for p,b in zip(P,bits):
            mass *= F(1 if b else p-1,p)
        hits = frozenset(k for k,p in enumerate(chosen,1) if window(p,k))
        yield hits,mass

def poisson_binomial(ps,m):
    if m < 0:
        return F(0)
    coeff = [F(1)] + [F(0)]*m
    for p in ps:
        a = F(1,p)
        coeff = [(1-a)*v + (a*coeff[i-1] if i else 0)
                 for i,v in enumerate(coeff)]
    return coeff[m]

def joint_formula(ks, mutant=False):
    ans = F(0)
    for qs in product(*(tuple(p for p in P if window(p,k)) for k in ks)):
        v = F(1)
        oldp=oldk=0
        for p,k in zip(qs,ks):
            v *= F(1,p)*poisson_binomial(
                (q for q in P if oldp<q<p), k-oldk-(0 if mutant else 1))
            oldp,oldk=p,k
        ans += v
    return ans

law = tuple(mask_law())
assert sum(m for _,m in law)==1
N=4
checks=0
for r in range(N+1):
    js=F(0)
    for ks in combinations(range(1,N+1),r):
        exact=sum((m for h,m in law if set(ks)<=h), F(0))
        assert exact==joint_formula(ks)
        js += exact
        checks+=1
    lhs=sum((m*comb(len([k for k in h if k<=N]),r) for h,m in law), F(0))
    assert lhs==js
assert joint_formula((1,),mutant=True)!=joint_formula((1,))

def w(d):
    return F(comb(2*(d-1),d-1),4**(d-1))

def positive_compositions(n,r):
    if r==0:
        if n==0:
            yield ()
        return
    for d in range(1,n+1):
        for ds in positive_compositions(n-d,r-1):
            yield (d,)+ds

def weight(ds):
    v=F(1)
    for d in ds:
        v*=w(d)
    return v

convchecks=0
for m in range(1,5):
    for N in range(2*m,15):
        lhs=sum((weight(ds) for n in range(2*m,N+1)
                 for ds in positive_compositions(n,2*m)),F(0))
        assert lhs==comb(N-m,m)
        convchecks+=1
print(f"{len(law)} exact masks, {checks} exact joint events, 5 choose-moment identities")
print(f"{convchecks} exact central-weight convolution identities; wrong interval rank rejected")

