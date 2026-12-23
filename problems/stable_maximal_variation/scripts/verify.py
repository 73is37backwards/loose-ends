#!/usr/bin/env python3
"""Independent diagnostics; numerical experiments do not establish the theorem."""
from fractions import Fraction as Q
from itertools import product
from math import cos, exp, expm1, gamma, log, pi, sin
from scipy.integrate import quad
from scipy.stats import levy_stable


def require(condition, detail):
    if not condition:
        raise AssertionError(detail)


def integrate(f, a, b):
    return quad(f, a, b, epsabs=8e-13, epsrel=8e-12, limit=400)[0]


def remainder(q):
    if q <= 0.001:
        return q*q*(0.5+q*(-1/6+q*(1/24+q*(-1/120+q/720))))
    return expm1(-q)+q


def compensated(beta, lam):
    return integrate(lambda s: remainder(s*lam)*s**(-1-beta), 0, 1) + integrate(
        lambda v: expm1(-lam/v)*v**(beta-1)+lam*v**(beta-2), 0, 1)


def variation(seq):
    return sum(abs(y-x) for x,y in zip(seq,seq[1:]))


def main():
    cdf_count = 0
    worst_cdf = 0.
    worst_multiplier = 0.
    peak_count = 0
    for alpha in (1.125, 1.25, 1.4, 1.5, 1.75, 1.875):
        beta = 2/alpha
        constant = compensated(beta,1.)
        require(abs(constant-gamma(-beta)) < 3e-9, ("normalization",alpha,constant))
        for lam in (0.25, 0.75, 1.6, 2**alpha, 4.):
            expected = constant * lam**beta
            err = abs(compensated(beta,lam)/expected-1)
            require(err < 2e-9, ("compensated multiplier",alpha,lam,err))
            worst_multiplier = max(worst_multiplier,err)
        for t in (0.35, 1., 2.):
            for x in (-2., -.75, 0., 1.5):
                cdf = .5+integrate(lambda k: exp(-t*k**alpha)*sin(k*x)/k,0,45**(1/alpha)*t**(-1/alpha))/pi
                expected = levy_stable.cdf(x,alpha,0,scale=t**(1/alpha))
                err=abs(cdf-expected)
                require(err < 2e-9, ("CDF",alpha,t,x,err))
                worst_cdf=max(worst_cdf,err)
                cdf_count+=1
        # A two-mode positive-time maximum at x=0: e^{-t} cos x - e^{-Lt} cos 2x.
        # This periodic function is a diagnostic of the local identity, not a BV
        # input on the whole line or evidence of a universal variation bound.
        L=2**alpha
        t=log(L)/(L-1)
        X=-exp(-t)+4*exp(-L*t)
        actual=exp(-t)*compensated(beta,1)-exp(-L*t)*compensated(beta,L)
        require(X>0 and actual<0 and abs(actual+constant*X)<5e-9, ("peak",alpha,t,X,actual))
        require(abs(actual-constant*X)>1e-3, ("wrong-sign negative control",alpha))
        peak_count+=1

    bins=0
    for xs in product((Q(-1),Q(0),Q(1,2),Q(2)), repeat=6):
        accum=[Q(0)]
        for x,y in zip(xs,xs[1:]):
            accum.append(accum[-1]+abs(y-x))
        for eps in (Q(1,2),Q(3,4),Q(5,3)):
            keys=[v//eps for v in accum]
            rep={k:xs[keys.index(k)] for k in keys}
            approx=[rep[k] for k in keys]
            require(all(abs(a-b)<eps for a,b in zip(xs, approx)),("uniform",xs))
            require(variation(approx)<=variation(xs),("variation",xs))
            bins+=1
    print(f"{cdf_count} Fourier CDF/scipy stable-law comparisons; max absolute error {worst_cdf:.3g}")
    print(f"30 multiplier rescalings; worst relative quadrature error {worst_multiplier:.3g}")
    print(f"{peak_count} temporal maxima; all sign-reversed curvatures rejected")
    print(f"{bins} exact rational finite-path binning tests")


if __name__=="__main__":
    main()
