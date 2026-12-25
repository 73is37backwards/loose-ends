#!/usr/bin/env python3
"""Independent arithmetic and numerical sanity checks, not a proof of the theorems.

Uses only the Python standard library. The universal estimates, including the
geometric/polar law and uniform remainder, are proved in Lean.
"""
from fractions import Fraction as F
from math import cos, exp, expm1, log, pi, sqrt, tanh


def mul(a, b):
    c = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            c[i+j] += x*y
    return c


def sub(a, b):
    c = [0] * max(len(a), len(b))
    for i, x in enumerate(a):
        c[i] += x
    for i, x in enumerate(b):
        c[i] -= x
    while len(c) > 1 and c[-1] == 0:
        c.pop()
    return c


def scale(a, k):
    return [k*x for x in a]


def cavity_polynomial():
    # d=n+5, ell on the denominator 35(d+2)(d+4), derived by common denominators.
    d = [5, 1]
    d1, d2, d4, two_d1 = [6, 1], [7, 1], [9, 1], [11, 2]
    den = scale(mul(d2, d4), 35)
    num = sub(sub(den, scale(mul(d, d4), -14)), mul(d, d2))
    gap = sub(mul(num, d1), mul(d, den))
    # 2*(2d/(2d+1))*ell*(ell-d/(d+1))-1.
    cleared = sub(scale(mul(mul(d, num), gap), 4), mul(mul(mul(d1, two_d1), den), den))
    expected = [2506350, 2295825, 867570, 184734, 23410, 1617, 46]
    assert cleared == expected and all(x > 0 for x in cleared)
    mutated = expected[:]
    mutated[0] -= 1
    assert cleared != mutated
    print("Cavity polynomial: exact coefficients and negative control pass.")


def rational_margins():
    lo, hi = F(314159, 100000), F(314160, 100000)
    b_lo, b_hi = F(16384, 4725)/hi, F(16384, 4725)/lo
    k_hi = F(64, 15)/lo
    E = F(117, 100)
    e0_lo = 1/(2*(F(9,8)*b_hi-F(4,5)))
    c1 = (2/k_hi**2-1)*E**2-(F(4,3)-b_lo**2)
    c2 = F(2,3)-2*E*(F(9,8)*b_hi-F(691,720))
    c3 = e0_lo-b_hi-1/(54*e0_lo)
    assert c1 > F(5,100000) and c2 > F(6,1000) and c3 > F(9,1000)
    assert F(25,162)>F(174,1225)
    print("Low-dimensional rational inequalities: exact margins pass.")


def gauss(n):
    """Gauss–Legendre nodes/weights on [-1,1], via elementary Newton iteration."""
    xs, ws = [], []
    for i in range(1, n+1):
        x = cos(pi*(i-.25)/(n+.5))
        for _ in range(50):
            p0,p1=1.,x
            for k in range(2,n+1):
                p0,p1=p1,((2*k-1)*x*p1-(k-1)*p0)/k
            dp=n*(x*p1-p0)/(x*x-1)
            y=x-p1/dp
            if abs(y-x)<2e-15:
                x=y
                break
            x=y
        xs.append(x);ws.append(2/((1-x*x)*dp*dp))
    return xs,ws


def shell_variance(d, L, order=64):
    xs, ws = gauss(order)
    # Radius is b*exp(-T/d), with T on [0,L] having normalized exp(-T) density.
    Z = -expm1(-L)
    b = exp(-log(Z)/d)
    # Integrate directly in T rather than use the analytic moment expansion.
    ts=[L*(x+1)/2 for x in xs]
    rt=[b*exp(-t/d) for t in ts]
    pw=[w*L/2*exp(-t)/Z for t,w in zip(ts,ws)]
    # Actual cosine density, normalized numerically.
    aw=[w*(1-x*x)**((d-3)/2) for x,w in zip(xs,ws)]
    normal=sum(aw);aw=[w/normal for w in aw]
    second=2*sum(w*r*r for w,r in zip(pw,rt))
    mean=0.
    for i,r in enumerate(rt):
        for j in range(i+1):
            s=rt[j]
            mean+=pw[i]*pw[j]*(1 if i==j else 2)*sum(
                w*sqrt(max(0,r*r+s*s-2*r*s*z)) for z,w in zip(xs,aw))
    return second-mean*mean


def check_limit():
    a,b=1.,3.
    for _ in range(60):
        p=(a+b)/2
        if p<3*tanh(p/2):a=p
        else:b=p
    p=(a+b)/2
    z=-expm1(-p)
    eta=1-p/expm1(p)
    var=1-p*p*exp(p)/expm1(p)**2
    val=7/16-log(z)-eta+var
    assert abs(p-2.5756789099)<1e-8
    errors=[]
    for d in (32,64,128):
        v=shell_variance(d,p)
        coefficient=d*d*(v-1/(2*d))
        errors.append(abs(coefficient-val))
        print(f"d={d:3d}: scaled coefficient {coefficient:.9f}; predicted {val:.9f}")
    assert errors[2]<errors[1]<errors[0] and errors[2]<0.025
    # Deliberately wrong sign in the limiting coefficient must be rejected.
    assert abs((128**2*(shell_variance(128,p)-1/256))-(-val))>0.1
    print("Independent finite-dimensional quadrature and negative control pass.")


if __name__=="__main__":
    cavity_polynomial()
    rational_margins()
    check_limit()
