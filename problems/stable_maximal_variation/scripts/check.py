"""Independent numerical cross-checks, not a proof.
Requires SciPy (tested with 1.17.0); Python assertions remain active with -O.
"""
import math
import numpy as np
from scipy.integrate import quad
from scipy.stats import levy_stable


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def profile(alpha, t, z):
    return float(levy_stable.cdf(z / t ** (1 / alpha), alpha, 0))


def freq(alpha, t, z, power):
    # Derivative signs are supplied by the caller.
    return quad(lambda k: math.exp(-t * k**alpha) * math.sin(k*z) * k**power,
                0, np.inf, epsabs=2e-10, epsrel=2e-10)[0] / math.pi


def remainder(q):
    if q < 0.01:
        return q*q*(0.5 + q*(-1/6 + q*(1/24 + q*(-1/120 + q/720))))
    return math.expm1(-q)+q


def check_case(alpha, t, z):
    beta = 2/alpha
    c = math.gamma(2-beta)/(beta*(beta-1))
    f = profile(alpha, t, z)
    u_t = -freq(alpha, t, z, alpha-1)
    u_xx = -freq(alpha, t, z, 1)
    half_utt = 0.5*freq(alpha, t, z, 2*alpha-1)
    # Check SciPy's independent CDF against the normalized Fourier convention.
    require(abs(f-(0.5+freq(alpha,t,z,-1))) < 3e-8, 'CDF normalization')
    def scaled_res(s):
        if s == 0:
            return half_utt
        if s < 0.05:
            # Stable subtraction at s=0; use the frequency remainder.
            return quad(lambda k: math.exp(-t*k**alpha)*math.sin(k*z)
                        *remainder(s*k**alpha)/k/(s*s) if k else 0,
                        0,np.inf,epsabs=1e-9,epsrel=1e-9)[0]/math.pi
        return (profile(alpha,t+s,z)-f-s*u_t)/(s*s)
    near = quad(scaled_res,0,1,weight='alg',wvar=(1-beta,0),
                epsabs=3e-8,epsrel=3e-8)[0]
    # Independent CDF at large time; integrate the linear compensation exactly.
    far = quad(lambda w: (0.5-f) if w==0 else profile(alpha,t+1/w,z)-f,
               0,1,weight='alg',wvar=(beta-1,0),epsabs=3e-8,epsrel=3e-8)[0]
    actual = near+far-u_t/(beta-1)
    target = -c*u_xx
    require(abs(actual-target) <= 3e-6*max(1,abs(target)), (alpha,t,z,actual,target))
    # Sign mutation: the opposite curvature sign must be rejected.
    require(abs(actual+target)>1e-3, 'wrong-sign negative control')
    return abs(actual-target)


if __name__ == '__main__':
    errors=[check_case(a,t,z) for a in (1.2,1.5,1.8) for t,z in ((.6,.9),(1.2,-1.4))]
    print(f'{len(errors)} compensated identity checks; max absolute error {max(errors):.3g}; six wrong-sign controls rejected')
