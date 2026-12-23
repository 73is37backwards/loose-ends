#!/usr/bin/env python3
"""Independent checks of the finite identities, domination and sharpness scale.
Exact rational arithmetic is used for elementary symmetric identities and inequalities;
Decimal (50 digits) for noninteger powers. Not used by the Lean proof.
"""
from decimal import Decimal as D, localcontext
from fractions import Fraction as F
from itertools import combinations, product
from math import comb, factorial, prod
from random import Random

rng = Random(201507112)


def elem(v, k):
    return sum((prod(t) for t in combinations(v, k)), start=F(0))


def check_exact():
    cases = 0
    for n in range(1, 7):
        for v in product((F(0), F(1, 3), F(1)), repeat=n):
            S = sum(v)
            es = [elem(v, k) for k in range(n+1)]
            for k in range(n+1):
                assert es[k] <= comb(n, k)*(S/n)**k
                if S >= k:
                    assert factorial(k)*es[k] >= (S-k)**k
                if k < n:
                    marked = sum(v[i]*elem(v[:i]+v[i+1:], k) for i in range(n))
                    outside = sum(prod(v[i] for i in I)*(S-sum(v[i] for i in I))
                                  for I in combinations(range(n), k))
                    erased = sum(elem(v[:i]+v[i+1:], k) for i in range(n))
                    assert marked == outside == (k+1)*es[k+1]
                    assert erased == (n-k)*es[k]
                    assert n*(k+1)*es[k+1] <= S*(n-k)*es[k]
                cases += 1
    # The unnormalized sum is not the symmetric mean.
    assert elem((F(1),)*5, 3) > (sum((F(1),)*5)/5)**3
    # Forgetting the subtraction of k is false for the collision lower bound.
    v = (F(1),)*5
    assert factorial(3)*elem(v, 3) < sum(v)**3
    return cases


def pm(v, r):
    if r is None:
        return min(v)
    if r == 0:
        return (sum(x.ln() for x in v)/D(len(v))).exp()
    return (sum(x**r for x in v)/D(len(v)))**(1/r)


def mixed(v, k, s, q):
    if len(v) < k:
        return pm(v, q)
    return pm([pm(t, q) for t in combinations(v, k)], s)


def check_domination():
    m = 0
    for k in range(2, 8):
        for n in range(1, 10):
            for _ in range(6):
                v = tuple(D(rng.randint(1, 100))/D(rng.randint(1, 20)) for _ in range(n))
                s = (D(1)+D(k))/2
                for q in (None, D(-5), D(-1), D(0)):
                    p = s/D(k)
                    u = mixed(v, k, s, q)
                    assert u <= pm(v, p)*(1+D('1e-44'))
                    m += 1
    # q>0 cannot in general be silently admitted.
    v = (D(1), D(100))
    assert mixed(v, 2, D('1.5'), D(1)) > pm(v, D('0.75'))
    # The n<k convention is essential: replacing it by P_s breaks domination.
    assert pm(v, D('1.5')) > pm(v, D('0.5'))
    return m


def check_asymptotic():
    checks = 0
    for k, s in ((2, D('1.5')), (3, D('1.5')), (5, D('2.5')), (8, D('2'))):
        p = s/D(k)
        K = (1-p)**(-1/p)
        es = [D(1)] + [D(0)]*k
        S = D(0)
        for n in range(1, 10001):
            y = D(n)**(-p)
            S += y
            for j in range(min(n,k), 0, -1):
                es[j] += y*es[j-1]
            if n < k or n not in (k, 2*k, 100, 1000, 10000):
                continue
            scaled = D(n)*(es[k]/D(comb(n,k)))**(1/s)
            if S >= k:
                lower = ((S-k)/D(n)**(1-p))**(1/p)
                assert lower <= scaled*(1+D('1e-44'))
            assert scaled <= K*(1+D('1e-44'))
            checks += 1
        print(f'k={k}, s={s}: nM/K at n=10000 = {scaled/K:.9f}')
    return checks


if __name__ == '__main__':
    with localcontext() as ctx:
        ctx.prec=50
        a=check_exact()
        b=check_domination()
        c=check_asymptotic()
        print(f'{a} exact rational cases; {b} finite mean comparisons; {c} harmonic scale checks; 4 negative controls.')
        print('ALL_CHECKS_OK')
