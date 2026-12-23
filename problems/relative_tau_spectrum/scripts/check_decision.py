"""Finite membership and independent positive certificates for the divisor-count spectrum."""
from itertools import product
from math import gcd,prod
from functools import reduce
from random import Random
from sympy import factorint,isprime

def evaluate(c,x,t):
    v=0
    for a in reversed(c): v=(v*x+a)%t
    return v

def decision(c,t):
    assert t>0
    primes=list(map(int,factorint(t)))
    for es in product(*(range(t) for _ in primes)):
        H=prod(e+1 for e in es)
        if t%H: continue
        A=prod(p**e for p,e in zip(primes,es))
        U=t//H
        D=reduce(gcd,(q-1 for q in map(int,factorint(U))),0)
        for x in range(t):
            if gcd(x,t)!=1: continue
            if evaluate(c,A*pow(x,D,t),t)==0:
                return A,H,U,D,x
    return None

def bezout(xs):
    def egcd(a,b):
        if b==0:return a,1,0
        g,s,t=egcd(b,a%b)
        return g,t,s-(a//b)*t
    g=xs[0]; cs=[1]
    for v in xs[1:]:
        g,s,t=egcd(g,v)
        cs=[s*c for c in cs]+[t]
    assert sum(c*v for c,v in zip(cs,xs))==g
    return g,cs

def certificate(c,t,cert):
    A,H,U,D,x=cert
    assert H*U==t and prod(e+1 for e in factorint(A).values())==H
    if U==1:
        assert evaluate(c,A,t)==0; return
    qs=[int(q) for q,e in factorint(U).items() for _ in range(e)]
    g,cs=bezout([q-1 for q in qs])
    assert g==D
    bs=[]
    for a in cs:
        r=pow(x,a,t)
        b=r
        while b<=max([1]+bs) or not isprime(b):b+=t
        assert gcd(b,t)==1
        bs.append(b)
    assert len(set(bs))==len(bs) and prod(qs)==U
    nmod=A%t
    for q,b in zip(qs,bs):nmod=nmod*pow(b,q-1,t)%t
    assert evaluate(c,nmod,t)==0

rng=Random(20261223)
polys=[[0],[1],[-6],[0,1],[-2,1],[1,-1,1],[1,1],[-1,2],[4,-3,2,-1]]
polys.extend([rng.choices(range(-5,6),k=rng.randrange(1,5)) for _ in range(80)])
Tmax=32
N=50000
tau=[0]*(N+1)
for d in range(1,N+1):
    for n in range(d,N+1,d):tau[n]+=1
pos=neg=0
for c in polys:
    decisions={t:decision(c,t) for t in range(1,Tmax+1)}
    for t,cert in decisions.items():
        if cert is not None:
            certificate(c,t,cert);pos+=1
        else: neg+=1
    for n in range(1,N+1):
        t=tau[n]
        if t<=Tmax and evaluate(c,n,t)==0:assert decisions[t] is not None,(c,n,t)
for t in range(1,Tmax+1):
    assert decision([0],t) is not None
    assert (decision([1],t) is not None)==(t==1)
    assert (decision([-6],t) is not None)==(6%t==0)
    assert decision([0,1],t) is not None
    assert (decision([1,-1,1],t) is not None)==(t==1)
t=119; c=[-2,1]
cert=decision(c,t); assert cert is not None;certificate(c,t,cert)
assert isprime(379) and isprime(541)
assert pow(379,6,t)*pow(541,16,t)%t==2
print(f"{pos} constructive positive certificates, {neg} rejection cases, {len(polys)*N} bounded n/polynomial cross-checks, T=119 witness verified.")
