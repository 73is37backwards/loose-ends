#!/usr/bin/env python3
"""Independent exact finite diagnostics of the upper-bound argument."""
from fractions import Fraction as F
from itertools import product,combinations

def tri(x):
    return max(F(0),1-abs(x))

def shifts(logs):
    return [sum((F(b)*p for b,p in zip(m,logs)),F(0)) for m in product((0,1),repeat=len(logs))]

def energy(logs,u=F(0)):
    s=shifts(logs)
    return sum((tri(u+a-b) for a,b in product(s,s)),F(0))/len(s)

def signed(logs,u=F(0)):
    return sum((F(1,2**sum(d!=0 for d in e))*tri(u+sum((F(d)*x for d,x in zip(e,logs)),F(0)))
                for e in product((-1,0,1),repeat=len(logs))),F(0))

def normalized_length(logs):
    xs=sorted(set(shifts(logs)))
    return (1+sum(min(F(1),y-x) for x,y in zip(xs,xs[1:])))/2**len(logs)

def mask_mass(mask,q):
    out=F(1)
    for v,p in zip(mask,q):out*=p if v else 1-p
    return out

def check():
    xs=[F(1,3),F(2,3),F(4,3),F(7,3),F(11,3),F(16,3)]
    N=0; C=0
    for k in range(7):
        for S in combinations(xs,k):
            E=energy(S)
            for u in (-F(1,2),F(0),F(1,2),F(5,3)):
                assert signed(S,u)==energy(S,u)
                assert energy(S,u)<=E
                N+=1
            assert E*normalized_length(S)>=1
            for t in (F(1,4),F(3,2),F(5)):
                D=energy(S+(t,))-E
                assert 0<=D<=E
                C+=1
    # Finite block tilt and the pointwise squared-increment inequality.
    past=(F(1,3),F(4,3),F(7,3))
    fresh=(F(5,2),F(7,2),F(11,2),F(13,2))
    q=[F(1,p) for p in (5,7,11,13)]
    qp=[2*p/(1+p) for p in q]
    factor=F(1)
    for p in q: factor*=1+p
    E=energy(past)
    lhs=rhs=F(0)
    for m in product((0,1),repeat=4):
        S=tuple(t for t,v in zip(fresh,m) if v)
        D=energy(past+S)-E
        assert D>=0
        assert D*D<=E*2**sum(m)*D
        assert mask_mass(m,q)*2**sum(m)==factor*mask_mass(m,qp)
        lhs+=mask_mass(m,q)*D*D
        rhs+=mask_mass(m,qp)*D
    assert lhs<=E*factor*rhs
    # Negative control: if the neutral term is omitted, empty-product energy fails.
    assert energy(())==1 and sum([])!=energy(())
    return N,C,16

if __name__=='__main__':
    print("signed correlation identities, energy increments, tilted masks",check())
    print("negative controls passed")
