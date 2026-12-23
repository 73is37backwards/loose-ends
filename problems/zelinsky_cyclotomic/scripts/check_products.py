"""Independent finite tests of the mixed-index classification.
Positive examples construct actual prime bases and check the modular certificate.
Negative examples test all 2 <= n <= 10000 (not a proof of nonexistence).
"""
from itertools import combinations
from functools import reduce
from math import gcd, prod
from sympy import Poly, Symbol, cyclotomic_poly, factorint, isprime, primitive_root
from sympy.ntheory.modular import crt

x = Symbol("x")
indices = [m for m in range(1,37) if len(factorint(m)) >= 2]
polys = {m: list(map(int,Poly(cyclotomic_poly(m,x),x).all_coeffs())) for m in indices}

def eval_mod(m,n,q):
    v=0
    for c in polys[m]:
        v=(v*n+c)%q
    return v

def criterion(ms):
    g=reduce(gcd,ms)
    if g==1:
        return True,None,None
    fs=factorint(g)
    if len(fs)!=1:
        return False,None,None
    p=int(next(iter(fs)))
    if p==2:
        return False,None,None
    for m in ms:
        s=m
        while s%p==0:
            s//=p
        if ((p-1)//2)%s==0:
            return True,p,s
    return False,None,None

def prime_ap(moduli,residues,min_val):
    r,M=map(int,crt(moduli,residues))
    n=r+max(0,(min_val-r)//M+1)*M
    assert gcd(r,M)==1 and n>min_val
    while not isprime(n):
        n+=M
    return n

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

def construct(ms,p,s):
    if p is None:
        m=ms[0]
        first=prime_ap([2*m],[1],max(ms))
        qs=[first]; hs=[m]
    else:
        first=p
        qs=[p]; hs=[s]
    for l in map(int,factorint((first-1)//2)):
        m=next(m for m in ms if m%l!=0)
        if l==2:
            q=prime_ap([m,4],[1,3],max(max(ms),*qs))
        else:
            q=prime_ap([2*m,l],[1,2],max(max(ms),*qs))
        qs.append(q);hs.append(m)
    D,cs=bezout([q-1 for q in qs])
    assert D==2
    us=[]
    for q,h in zip(qs,hs):
        assert (q-1)%(D*h)==0
        u=pow(int(primitive_root(q)),(q-1)//(D*h),q)
        assert any(eval_mod(m,pow(u,D,q),q)==0 for m in ms)
        us.append(u)
    bases=[]
    for c in cs:
        b=prime_ap(qs,[pow(u,c,q) for u,q in zip(us,qs)],max([1]+bases))
        assert isprime(b)
        bases.append(b)
    assert len(set(bases))==len(bases)
    T=prod(qs) # exact tau(N), with N=prod(b**(q-1)).
    nmod=reduce(lambda a,v:a*pow(v[0],v[1]-1,T)%T,zip(bases,qs),1)
    assert prod(eval_mod(m,nmod,T) for m in ms)%T==0

N=10000
tau=[0]*(N+1)
for d in range(1,N+1):
    for n in range(d,N+1,d):
        tau[n]+=1
res={m:[0,0]+[eval_mod(m,n,tau[n]) for n in range(2,N+1)] for m in indices}
positive=negative=0
for r in range(1,4):
    for ms in combinations(indices,r):
        yes,p,s=criterion(ms)
        if yes:
            construct(ms,p,s)
            positive+=1
        else:
            assert all(prod(res[m][n] for m in ms)%tau[n] for n in range(2,N+1)),ms
            negative+=1
assert (positive,negative)==(355,478)
print(f"{positive} constructive certificates; {negative*(N-1)} negative finite tests ({negative} families).")
