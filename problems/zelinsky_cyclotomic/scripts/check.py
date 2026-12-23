"""Finite checks for the cyclotomic divisor-count obstruction.
The proof is universal; these tests are independent checks of its formulation."""
from math import isqrt
from sympy import cyclotomic_poly, factorint, Poly, primerange, Symbol

x = Symbol("x")
def evaluate_mod(coefficients, n, modulus):
    acc = 0
    for c in coefficients:
        acc = (acc*n + c) % modulus
    return acc

max_m, max_n, max_q = 100, 30_000, 137
polys = {m: [int(c) for c in Poly(cyclotomic_poly(m, x), x).all_coeffs()]
         for m in range(1, max_m+1)}
tau = [0]*(max_n+1)
for d in range(1, max_n+1):
    for n in range(d, max_n+1, d):
        tau[n] += 1
# Cross-check the sieve against the independent divisor-pair formula.
for n in range(1, max_n+1, 13):
    direct = sum(1 if d*d == n else 2 for d in range(1,isqrt(n)+1) if n%d == 0)
    assert direct == tau[n], (n,direct,tau[n])
print("divisor-pair cross-checks:", len(range(1,max_n+1,13)))
num_checks = 0
for m, coeffs in polys.items():
    if len(factorint(m)) < 2:
        continue
    for n in range(2, max_n+1):
        assert evaluate_mod(coeffs, n, tau[n]) != 0, (m,n,tau[n])
        num_checks += 1
    assert evaluate_mod(coeffs, 1, tau[1]) == 0
print("nonexistence checks:", num_checks)

root_checks = 0
ramified_checks = 0
for m, coeffs in polys.items():
    for q in map(int, primerange(2, max_q+1)):
        r = m
        while r % q == 0:
            r //= q
        for b in range(q):
            if evaluate_mod(coeffs, b, q):
                continue
            assert b != 0
            order = 1
            v = b
            while v != 1:
                v = v*b % q
                order += 1
                assert order <= q-1
            assert order == r, (m,q,b,order,r)
            root_checks += 1
            ramified_checks += int(m % q == 0)
print("root-order checks:", root_checks, "(including",ramified_checks,"with q dividing m)")

positive_checks = 0
for m, coeffs in polys.items():
    rm = factorint(m)
    if m == 1:
        for q in primerange(3, max_q+1):
            assert evaluate_mod(coeffs, int(q), 2) == 0
            positive_checks += 1
    elif len(rm) == 1:
        p = int(next(iter(rm)))
        for q in map(int, primerange(2, 20*max_q+1)):
            if q != p:
                assert evaluate_mod(coeffs, pow(q,p-1,p), p) == 0
                positive_checks += 1
print("positive family checks:", positive_checks)
# Negative controls: dropping the composite-index restriction gives false claims.
assert evaluate_mod(polys[2], 3, tau[3]) == 0
assert evaluate_mod(polys[3], 7**2, 3) == 0
print("negative controls passed")
