#!/usr/bin/env python3
"""Independent exact interval-intersection checksum (Python stdlib only).

At fixed x each component is a+b/r between the finitely many radii where
x +- r or x +- Rr hits a boundary. A positive mixture has the same form
there, so either endpoint is maximal. The last interval decreases to zero.
This computes a real-radius supremum rather than sampling radii.
"""
from fractions import Fraction as Q
from itertools import product

def walls(L, b=Q(1,2)):
    return ((-L-1,-L,Q(1)),(-L,L,b),(L,L+1,Q(1)))
def avg(pieces,x,r):
    return sum(h*max(Q(0),min(x+r,hi)-max(x-r,lo))
               for lo,hi,h in pieces)/(2*r)
def supremum(pieces,x,mix):
    edges={u for lo,hi,_ in pieces for u in (lo,hi)}
    rs=sorted({abs(x-z)/a for a,_ in mix for z in edges if z!=x})
    vals=[sum(w*avg(pieces,x,a*r) for a,w in mix) for r in rs+[rs[0]/2]]
    return max(vals)
def require(cond, label):
    if not cond: raise AssertionError(label)
def signed(q): return 2*q[0]-2*q[1]+2*q[2]-2*q[3]+2*q[4]
def test(L):
    L=Q(L); e=1/(2*L); mix=((Q(1),1-e),(Q(2),e)); f=walls(L)
    V=Q(1,2)-e/4+(1+e)/(4*L)
    C=(1-e/2)*(L+2)/(2*(L+1))
    xs=(-L-Q(1,2),-1,0,1,L+Q(1,2))
    q=[supremum(f,Q(x),mix) for x in xs]
    margin=(L**2-6*L-2)/(4*L**2*(L+1))
    require(q[0]==q[4]==1 and q[1]==q[3]==V and q[2]>=C,(L,q))
    require(signed(q)-3>=margin>0,(L,margin))
    baseline=[supremum(f,Q(x),((Q(1),Q(1)),)) for x in xs]
    require(signed(baseline)-3 == -1/(L*(L+1)),('pure box control',L))
    if L==12:
        tails=[supremum(f,Q(x),mix) for x in (-10013,10013)]
        require(signed(q)-sum(tails)>3,('finite endpoint',q,tails))
        print(f"L=12: maxima {q}, tail values {tails}, signed excess including tails {signed(q)-sum(tails)-3}")
    return margin
if __name__=="__main__":
    for i in range(14,101): test(Q(i,2))
    print("87 rational widths L=7,7.5,...,50: all certificates and pure-box controls passed.")
