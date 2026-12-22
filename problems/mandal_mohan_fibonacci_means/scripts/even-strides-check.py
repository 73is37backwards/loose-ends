"""Independent direct modular recurrence check of the theorem's formula."""
from math import gcd

def fib(n, mod=None):
    a,b=0,1
    for _ in range(n):
        a,b=b,a+b
        if mod:
            a,b=a%mod,b%mod
    return a,b

def base(d,k):
    if d%4==0:
        return 3 if k%2==0 else 5
    m=d//2
    a,b=fib(m)
    L=2*b-a
    return L if L%2 else L//4

count=0
for d in range(4,82,2):
    if d==6: continue
    for k in range(12):
        q=base(d,k)
        assert q>1 and q%2
        for a in range(1,5):
            n=q**a
            if n>10000: break
            c,e=fib(d,n)
            for r in range(13):
                x,y=fib(r,n)
                S=0
                for _ in range(n):
                    x,y=((e-c)*x+c*y)%n, (c*x+e*y)%n
                    S=(S+pow(x,k,n))%n
                assert S==0,(d,k,r,a,q,S)
                count+=1
print(f"Verified {count:,} direct modular recurrence checks.")
