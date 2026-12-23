"""Check the finite-support construction on all <=4 prime bases below 20."""
from itertools import combinations
from math import gcd,prod
from sympy import isprime,nextprime,primerange

count=0
for k in range(5):
    for B in combinations(map(int,primerange(2,20)),k):
        L=prod(b for b in B if b!=2)
        r,M=8*L+1,16*L
        assert gcd(r,M)==1
        p=r
        while p <= max((2,*B)) or not isprime(p):
            p+=M
        t=int(nextprime(p))
        assert p%16==9 and t>p
        assert all(pow(b,(p-1)//2,p)==1 for b in B)
        assert ((p-1)//4)%4 != 0 and (p-1)//4 < t
        assert gcd(4*p,p*t)==p and ((p-1)//2)%4==0
        count+=1
assert count==163
print("163 finite-support constructions; all congruences and order obstructions checked.")
