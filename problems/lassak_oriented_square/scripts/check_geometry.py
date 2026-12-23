#!/usr/bin/env python3
"""Independent exact checks of the triangle and dual-vector bounds."""
from itertools import product
import random
from fractions import Fraction

def norm2(v): return sum(t*t for t in v)
def sub(u,v): return tuple(a-b for a,b in zip(u,v))
def add(u,v): return tuple(a+b for a,b in zip(u,v))
def within_bound(total,d2):
    # total^2 <= (2 + sqrt(3))*d2; compare rational integers exactly.
    e=total*total-2*d2
    return e<=0 or e*e<=3*d2*d2

def triangle_check(u,v):
    pts=((0,0),u,v)
    W=max(p[0] for p in pts)-min(p[0] for p in pts)
    H=max(p[1] for p in pts)-min(p[1] for p in pts)
    d2=max(norm2(u),norm2(v),norm2(sub(u,v)))
    assert within_bound(W+H,d2),(u,v,W,H,d2)
    # Verify the same assertion on the signed edge vectors as independent form.
    edges=(u,sub(v,u),sub((0,0),v))
    ax=sum(abs(e[0]) for e in edges); ay=sum(abs(e[1]) for e in edges)
    assert ax==2*W and ay==2*H
    assert within_bound(ax+ay,4*d2)
    # For nondegenerate triangles, the barycentric candidate exactly meets
    # all three supporting halfplanes at their prescribed square margins.
    area2=abs(u[0]*v[1]-u[1]*v[0])
    if area2:
        s=Fraction(area2,W+H)
        sides=[sub(v,u),sub((0,0),v),u]
        lambdas=[s*Fraction(abs(e[0])+abs(e[1]),2*area2) for e in sides]
        assert sum(lambdas)==1 and min(lambdas)>0
        z=tuple(sum(l*p[i] for l,p in zip(lambdas,pts)) for i in range(2))
        corners=[add(z,(Fraction(i,2)*s,Fraction(j,2)*s)) for i,j in product((-1,1),repeat=2)]
        sign=1 if u[0]*v[1]-u[1]*v[0]>0 else -1
        for p,q in zip(pts,pts[1:]+pts[:1]):
            e=sub(q,p)
            cs=[sign*(e[0]*(x[1]-p[1])-e[1]*(x[0]-p[0])) for x in corners]
            assert min(cs)==0,(pts,z,s,cs)

n=0
for a,b,c,d in product(range(-6,7),repeat=4):
    triangle_check((a,b),(c,d)); n+=1
rng=random.Random(1717)
for _ in range(10000):
    triangle_check(tuple(rng.randint(-10**6,10**6) for _ in range(2)),tuple(rng.randint(-10**6,10**6) for _ in range(2))); n+=1
# A simple rational negative control: replacing (2+sqrt(3)) by 3.7 fails.
u=(97,26);v=(26,97);d2=max(norm2(u),norm2(v),norm2(sub(u,v)))
assert 10*(97+97)**2>37*d2
print(f'{n} exact integer triangles; barycentric contacts and dual-vector identities passed; tightened constant rejected.')
