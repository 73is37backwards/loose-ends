#!/usr/bin/env python3
"""Independent exact check of the four-coordinate witness, using only the Python standard library."""
from fractions import Fraction as Q
from itertools import combinations, combinations_with_replacement
from functools import cmp_to_key
from collections import Counter

def dot(x,y): return sum(a*b for a,b in zip(x,y))
def sub(x,y): return tuple(a-b for a,b in zip(x,y))
def cross(x,y): return (x[1]*y[2]-x[2]*y[1],x[2]*y[0]-x[0]*y[2],x[0]*y[1]-x[1]*y[0])
def det(x,y,z): return dot(x,cross(y,z))
def centre(v): return tuple(sum(t)/len(v) for t in zip(*v))
def order_face(v,normal):
    # Drop a coordinate with nonzero normal. Sort cyclically in the resulting plane,
    # by exact comparisons of ray half-planes and 2x2 determinants.
    k=next(i for i in range(3) if normal[i]!=0)
    ix=[i for i in range(3) if i!=k]
    c=centre(v)
    def xy(p): return [p[i]-c[i] for i in ix]
    def half(u): return 0 if u[1]>0 or (u[1]==0 and u[0]>=0) else 1
    def cmp(p,q):
        x,y=xy(p),xy(q)
        if half(x)!=half(y):return half(x)-half(y)
        return (x[0]*y[1]<x[1]*y[0])-(x[0]*y[1]>x[1]*y[0])
    return sorted(v,key=cmp_to_key(cmp))

def check(mult):
    # p_i=32*x_i; use q=(p0,p1,p2), p3=32-p0-p1-p2.
    # Require unit lower bounds p_i>=-1, pair half-spaces p_i+p_j>=mult.
    forms=[((1,0,0),0),((0,1,0),0),((0,0,1),0),((-1,-1,-1),32)]
    walls=[(A,-1-b) for A,b in forms]
    for (A,b),(D,e) in combinations(forms,2):
        walls.append((tuple(s+t for s,t in zip(A,D)),mult-b-e))
    pts=set()
    for (u,p),(v,q),(w,r) in combinations(walls,3):
        d=det(u,v,w)
        if d==0: continue
        uv,vw,wu=cross(u,v),cross(v,w),cross(w,u)
        x=tuple(Q(p*vw[i]+q*wu[i]+r*uv[i],d) for i in range(3))
        if all(dot(n,x)>=b for n,b in walls): pts.add(x)
    pts=sorted(pts)
    assert pts
    c=centre(pts)
    volume6=Q(0); sizes=Counter()
    for n,b in walls:
        face=[p for p in pts if dot(n,p)==b]
        if len(face)<3:continue
        vs=order_face(face,n);sizes[len(vs)]+=1
        for j in range(1,len(vs)-1):
            volume6+=abs(det(sub(vs[0],c),sub(vs[j],c),sub(vs[j+1],c)))
    # An n-point set translates into the coordinate simplex in the sum=32 hyperplane
    # iff the sum of its coordinate minima is nonnegative.
    bary=[p+(32-sum(p),) for p in pts]
    vals=[sum(min(col) for col in zip(*P)) for P in combinations_with_replacement(bary,3)]
    result=volume6/32**3
    return len(pts),dict(sizes),len(vals),min(vals),result
v=check(2)
print("Witness: vertices, facet sizes, triples with repeats, minimum margin, volume ratio:",v)
assert v == (16,{3:4,6:6},816,0,Q(597,512))
bad=check(1)
print("Weakened pair bounds: minimum triple margin",bad[3])
assert bad[3]==-1
assert (597*121-36*512)**2-14*(28*512)**2==17685481
print("PASS")

