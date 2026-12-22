"""Independent integer check of the period-sum argument, not an infinite proof."""
from math import gcd, isqrt

def fib(n, mod=None):
    a,b=0,1
    for _ in range(n):
        a,b=b,a+b
        if mod is not None:
            a,b=a%mod,b%mod
    return a

def luc(n):
    a,b=2,1
    for _ in range(n):
        a,b=b,a+b
    return a

def prime(n):
    return n>=2 and all(n%j for j in range(2,isqrt(n)+1))

def at_one(d,k,s):
    C=1
    for j in range(k+1):
        C *= 1-s*(-1)**(d*min(j,k-j))*luc(d*abs(2*j-k))+(-1)**(d*k)
    return C

def block(n,d,k,s,T):
    # Independent Fibonacci recurrence, scanning a single block of the stride.
    a,b,total=0,1,0
    for j in range(d*T):
        if j%d==0:
            i=j//d
            total=(total+(s if i%2 else 1)*pow(a,k,n))%n
        a,b=b,(a+b)%n
    return total

checks=skipped=0
for p in range(17,250):
    if not prime(p) or p%30 not in (17,23):
        continue
    n,T=fib(2*p),4*p
    assert n%2==1 and (n+1)%T==0
    assert fib(T,n)==0 and fib(T+1,n)==1
    for d in range(1,13):
        for k in range(1,9):
            for s in (-1,1):
                if k%2==0 and s*(-1)**(d*k//2)!=-1:
                    continue
                C=at_one(d,k,s)
                assert C!=0
                if gcd(C,n)!=1:
                    skipped+=1
                    continue
                assert block(n,d,k,s,T)==0, (p,d,k,s)
                checks+=1
# Check the actual length for a selected example directly (not just one block).
n=fib(34)
assert n==5702887
assert gcd(n,at_one(7,5,1))==1
def direct(n,d,k,s):
    a,b=0,1
    coeff1=fib(d-1,n)
    coeff2=fib(d,n)
    coeff3=fib(d+1,n)
    total=0
    for i in range(1,n+1):
        a,b=(coeff1*a+coeff2*b)%n,(coeff2*a+coeff3*b)%n
        total=(total+(s if i%2 else 1)*pow(a,k,n))%n
    return total
assert direct(n,7,5,1)==0
print(f"Verified {checks} eligible parameter triples; {skipped} coprimality exceptions omitted.")
print(f"Direct length-{n} check passed for stride 7, fifth powers, positive sign.")
