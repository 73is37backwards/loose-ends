#!/usr/bin/env python3
"""Independent exact digital checks and optional numerical sphere diagnostics.

The finite checks do not prove the energy theorem. Lean and the analytic proof
establish the asymptotic inequality. Requires Python 3.10+; --energy uses numpy.
"""
from fractions import Fraction as F
from collections import defaultdict
import argparse
import math

def raw(k: int) -> tuple[F,F]:
    """Digit reversal from base-four digits, independent of the Lean recursion."""
    a=b=F(0); den=2
    while k:
        digit=k%4; k//=4
        a+=F(digit%2,den); b+=F(digit//2,den);den*=2
    return a,b

def shift(x: F) -> F:
    x+=F(1,3)
    return x-math.floor(x)

def fold(x: F) -> F:
    return 2*min(x,1-x)

def param(k: int) -> tuple[F,F]:
    return tuple(fold(shift(z)) for z in raw(k))

def check_block(l: int,m: int, f=param) -> int:
    M=2**(m-1)
    cs=defaultdict(list)
    for k in range(l*4**m,(l+1)*4**m):
        x,y=f(k)
        assert 0<x<1 and 0<y<1
        i,j=math.floor(M*x),math.floor(M*y)
        assert F(i,M)<x<F(i+1,M) and F(j,M)<y<F(j+1,M)
        cs[i,j].append((x,y))
    assert len(cs)==M*M
    for (i,j), pts in cs.items():
        assert len(pts)==len(set(pts))==4
        assert sum(x for x,y in pts)==F(4*(2*i+1),2*M)
        assert sum(y for x,y in pts)==F(4*(2*j+1),2*M)
    return len(cs)

def cart(k: int):
    U,V=map(float,param(k//6))
    t=math.tan(math.pi/3*(U-.5))
    u=math.sqrt(2)*t/math.sqrt(1-t*t)
    b=2*V-1
    v=b*math.sqrt(1+u*u)/math.sqrt(2+u*u-b*b)
    den=math.sqrt(1+u*u+v*v)
    x,y,z=1/den,u/den,v/den
    return [(x,y,z),(-x,y,z),(y,x,z),(y,-x,z),(y,z,x),(y,z,-x)][k%6]

def expect_failure(fn):
    try: fn()
    except AssertionError: return
    raise AssertionError('mutant was not rejected')

def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('--energy',action='store_true')
    args=parser.parse_args()
    points=[param(k) for k in range(50000)]
    assert len(set(points))==len(points)
    assert all(0<x<1 and 0<y<1 for x,y in points)
    cells=blocks=0
    for m in range(1,8):
        for l in [0,1,2,3,7,13,257,1027,1234567]:
            cells+=check_block(l,m); blocks+=1
    # Mutations: no shift produces cell endpoints and reflected collisions;
    # shift without folding is generally not an affine-exact four-node grid.
    expect_failure(lambda:check_block(0,3,lambda k:tuple(fold(v) for v in raw(k))))
    expect_failure(lambda:check_block(0,3,lambda k:tuple(shift(v) for v in raw(k))))
    expect_failure(lambda:check_block(0,3,lambda k:(param(k)[0],param(k)[0])))
    print(f'PASS: {len(points)} distinct rational points, {blocks} aligned blocks, {cells} exact affine-moment cells; 3 negative controls')
    if args.energy:
        import numpy as np
        N=4096
        X=np.array([cart(k) for k in range(N)])
        assert np.max(np.abs(np.sum(X*X,axis=1)-1))<2e-15
        face=np.argmax(np.abs(X),axis=1)
        assert all(face[i]==(i%6)//2 and np.sign(X[i,face[i]])==(-1)**(i%2) for i in range(N))
        for n in [24,31,96,123,384,507,768,1024,1536,2057,4096]:
            P=X[:n]
            D=np.sqrt(np.maximum(0,2-2*(P@P.T)))
            np.fill_diagonal(D,0)
            for a in [.5,1.,1.5]:
                defect=2**(a+1)/(a+2)*n*n-float(np.sum(D**a))
                ratio=defect/(n**(1-a/2))
                print(f'n={n:4} alpha={a:.1f} scaled defect={ratio:.8f}')
if __name__=='__main__':main()
