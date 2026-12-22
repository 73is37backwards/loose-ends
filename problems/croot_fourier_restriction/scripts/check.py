#!/usr/bin/env python3
"""Independent finite checks for the Croot–Lev Problem 7.7 construction.

Exact integer identities are checked exhaustively on small binary blocks.
Complex Fourier checks use floating point and are diagnostics, not proofs of
the universal estimates or the large-modulus threshold.
"""
import cmath
import math
import random

def check(ok, label):
    if not ok:
        raise AssertionError(label)

def close(x, y, scale=1):
    return abs(x-y) <= 2e-8 * max(1, scale, abs(x), abs(y))

def dimensions(p):
    m = 1
    while 2 ** (2 * (m + 2)) <= p:
        m += 2
    return m

def block(m, p):
    q = 2 ** (2*m)
    parity = [(-1)**x.bit_count() if x < q else 0 for x in range(p)]
    score = [2*m-2*x.bit_count() if x < q else 0 for x in range(p)]
    f = [int(y == 1) for y in parity]
    g = [int(y == -1) for y in parity]
    h = [a * int(s > 0) for a, s in zip(f,score)]
    return q, parity, score, f, g, h

def check_exact(m):
    q, parity, score, f, g, h = block(m, 2 ** (2*m))
    check((sum(f),sum(g),sum(h),sum(score)) == (q//2,q//2,q//4,0),"mass/mean")
    h0 = [a*int(s > 0) for a,s in zip(g,score)]
    gap = sum(s*(a-b) for s,a,b in zip(score,h,h0))
    check(gap == 2*math.comb(2*m-2,m-1),"exact gap")
    check(2*(2*m-1)*gap >= q,"gap lower")
    check(all((a-b)==c for a,b,c in zip(f,g,parity)),"parity difference")
    # Explicit invalid mutation: replacing h by its complement inside f must
    # reverse the sign of the extremal gap relative to the same positive h0.
    h_bad = [a*int(s < 0) for a,s in zip(f,score)]
    check(sum(s*(a-b) for s,a,b in zip(score,h_bad,h0)) < 0, "negative support mutation")
    return q,gap

def roots(n):
    return [cmath.exp(2j*math.pi*z/n) for z in range(n)]

def dft(v):
    n=len(v); r=roots(n)
    return [sum(a*r[(x*z)%n] for x,a in enumerate(v)) for z in range(n)]

def geom(q,t):
    # Reduce t modulo one to avoid evaluating a large phase; near zero use
    # the finite sum directly rather than an ill-conditioned quotient.
    t=t-round(t)
    z=cmath.exp(2j*math.pi*t)
    if abs(1-z)<1e-8:
        return sum(cmath.exp(2j*math.pi*t*x) for x in range(q))
    return (1-cmath.exp(2j*math.pi*t*q))/(1-z)

def check_spectrum(p):
    m=dimensions(p);d=2*m
    q,parity,score,f,g,h=block(m,p)
    check(q <= p < 16*q and m%2==1,"block sizing")
    P=dft(parity); S=dft(score)
    F=dft(f); G=dft(g); H=dft(h)
    r=roots(p)
    for z in range(p):
        prod=math.prod(1-r[((1<<j)*z)%p] for j in range(d))
        check(close(P[z],prod,q),"parity product")
        check(close(P[z],F[z]-G[z],q),"Fourier linearity")
        check(abs(P[z]) <= q*(7/8)**m+2e-8*q,"parity spectral bound")
    check(close(S[0],0,q*d),"zero Fourier mode")
    # Reconstruct the score's transform from finite Fourier expansions of all
    # periodic square waves and truncated off-grid geometric sums.
    reconstructed=[0j]*p
    for j in range(d):
        rj=1<<j; L=2*rj
        wave=[1 if x<rj else -1 for x in range(L)]
        coeff=[z/L for z in dft(wave)]
        check(sum(abs(c) for c in coeff) <= 8*(1+math.log(L)),"wave coefficient Wiener bound")
        truncated=[wave[x%L] if x<q else 0 for x in range(p)]
        W=dft(truncated)
        for z in range(p):
            xhat=sum(c*geom(q,-k/L+z/p) for k,c in enumerate(coeff))
            check(close(W[z],xhat,q),"off-grid reconstruction")
            reconstructed[z]+=W[z]
        check(sum(abs(w) for w in W) <= 32*p*(1+math.log(p))**2,"wave Wiener bound")
    for a,b in zip(S,reconstructed):
        check(close(a,b,q*d),"score wave sum")
    check(sum(abs(z) for z in S) <= 32*p*d*(1+math.log(p))**2,"score Wiener bound")
    # Test Parseval including the omitted zero mode and arbitrary fractional
    # competitors. The exact universal gap comes from pointwise minimization.
    rng=random.Random(p)
    for h0 in ([a*int(s>0) for a,s in zip(g,score)],
               [a*rng.random() for a in g]):
        V=dft([a-b for a,b in zip(h,h0)])
        gap=sum(s*(a-b) for s,a,b in zip(score,h,h0))
        pair=sum(a.conjugate()*b for a,b in zip(S,V))/p
        check(close(pair,gap,q*d),"Parseval normalization")
        check(gap+2e-8*q*d >= 2*math.comb(d-2,m-1),"real competitor gap")
        discrepancy=max(abs(z) for z in V[1:])
        check(gap <= discrepancy*sum(abs(z) for z in S)/p+2e-8*q*d,"nonzero discrepancy")
        # Mutation: missing the factor 1/p cannot satisfy the same Parseval equation.
        check(not close(pair*p,gap,q*d),"reject omitted normalization")
    return p,m,q,max(abs(z) for z in P),sum(abs(z) for z in S)/p

if __name__=="__main__":
    total=0
    for m in (1,3,5,7,9):
        q,gap=check_exact(m); total+=q
        print(f"m={m}: Q={q}, exact gap={gap}")
    print(f"Exact block vectors tested: {total}")
    for p in (5,17,61,67,127,257,1031):
        p,m,q,peak,wiener=check_spectrum(p)
        print(f"p={p}, m={m}, Q={q}, parity peak={peak:.6g}, normalized score Wiener={wiener:.6g}")
    print("All checks passed (finite diagnostic, not asymptotic verification).")

