"""Reproduce the finite modular certificate, plus negative-control residues."""
from math import gcd,isqrt
from sympy import cyclotomic_poly, Poly, Symbol
p,q=73,6571
assert all(q%d for d in range(2,isqrt(q)+1))
assert all(p%d for d in range(2,isqrt(p)+1))
assert gcd(3,5)==1
def nmod(mod):
    return pow(3,72,mod)*pow(5,6570,mod)%mod
assert nmod(p)==27 and nmod(q)==1064
assert pow(27,2,p)==p-1
assert [pow(1064,e,q) for e in [365,73,5]]==[1,3985,4644]
x=Symbol("x")
def evaluate(index,value,mod):
    a=0
    for c in Poly(cyclotomic_poly(index,x),x).all_coeffs():
        a=(a*value+int(c))%mod
    return a
assert evaluate(292,nmod(p),p)==0
assert evaluate(365,nmod(q),q)==0
assert pow(2,9,p)==1 and pow(3,6,p)==p-1
for a in range(2,146,2):
    for b in range(2,146,2):
        residue=pow(2,a,p)*pow(3,b,p)%p
        assert pow(residue,18,p)==1
        assert evaluate(292,residue,p)*evaluate(365,residue,p)%p != 0
# Mutating the positive witness's first base from 3 to 2 destroys one root.
mut=pow(2,72,q)*pow(5,6570,q)%q
assert evaluate(365,mut,q)!=0
print("Muttika certificate; 5184 even-exponent residue tests; mutant rejected.")
