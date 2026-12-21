"""Arithmetic certificate for the Abelian Haar half-order theorem."""
from math import gcd
from collections import Counter

R = 75
MAXPERIOD = 56
ZERO = (0, 0)
E1, E2 = (1, 0), (0, 1)
BASES = (
    (E1, E2), ((-1, 0), (0, -1)),
    ((-1, 0), (-1, 1)), (E1, (1, -1)),
    ((0, -1), (1, -1)), (E2, (-1, 1)),
)
EXCEPTIONS = {(7, 1, 2): ([0, 2, 3, 4], [0, 1, 2, 4]),
              (7, 1, 4): ([0, 1, 2, 4], [0, 2, 3, 4])}

def all_lattices(limit):
    for h in range(1, limit + 1):
        for k in range(1, limit // h + 1):
            for r in range(h):
                yield h, k, r

def reduce(x, y, h, k, r):
    z, yi = divmod(y, k)
    return (x - z * r) % h, yi

def order_of_ray(x, y, h, k, r):
    t = k // gcd(k, y)
    return t * (h // gcd(h, t * x - (t * y // k) * r))

def all_rays():
    for s in range(1, MAXPERIOD + 1):
        for a in range(s + 1):
            b = s - a
            if gcd(a, b) == 1:
                for u,v in BASES:
                    yield (a+b, min(a,b), max(a,b),
                           a*u[0]+b*v[0], a*u[1]+b*v[1])

RAYS = tuple(dict.fromkeys(all_rays()))

def find_witness(h, k, r):
    n = h * k
    for ds, lo, hi, x, y in RAYS:
        t = order_of_ray(x, y, h, k, r)
        period = t * ds
        if period > MAXPERIOD:
            continue
        p,q = t*hi,t*lo
        assert p+q == period
        assert reduce(t*x,t*y,h,k,r) == ZERO
        m = p if p%2 == q%2 == 1 else period
        tau = period + p
        parity = m >= 4 and n > tau and 3*(n-tau)*(m//2) >= m*n
        if q == 0:
            if p == 2 or (p == 3 and n >= 24) or parity:
                return ("axis", x, y, t)
        else:
            if n <= 2 * period * (n // (period + p)):
                return ("stripe", x, y, t)
            if parity:
                return ("parity", x, y, t)
    return None

def check_exception(h,k,r,left,right):
    assert (h,k)==(7,1)
    assert len(set(left))==len(left) and len(set(right))==len(right)
    assert all(0<=x<7 for x in left+right)
    assert len(left)+len(right)>=7
    offsets={0,1,-r%7}
    for a in left:
        assert sum((b-a)%7 in offsets for b in right)==2
    for b in right:
        assert sum((b-a)%7 in offsets for a in left)==2

def main():
    counts = Counter()
    seen = set()
    for h,k,r in all_lattices(R):
        if ZERO in (reduce(1,0,h,k,r), reduce(0,1,h,k,r), reduce(1,-1,h,k,r)):
            counts["degenerate"]+=1
            continue
        w=find_witness(h,k,r)
        if w is None:
            key=h,k,r
            assert key in EXCEPTIONS,key
            check_exception(*key,*EXCEPTIONS[key])
            seen.add(key)
            counts["explicit"]+=1
        else:
            counts[w[0]]+=1
    assert seen == set(EXCEPTIONS)
    assert sum(counts.values())==sum(h*(R//h) for h in range(1,R+1))
    print("HNF checked:", sum(counts.values()))
    for n in range(76,180):
        for p in range(1,16):
            for q in range(min(p,15-p)+1):
                w=p+q
                if (p,q)==(1,0) or 4*n < 3*w**2:
                    continue
                m = p if p%2 == q%2 == 1 else w
                tau = w+p
                parity = m >= 4 and n > tau and 3*(n-tau)*(m//2) >= m*n
                axis = q==0 and (p==2 or p==3 and n>=24)
                stripe = q>0 and n<=2*w*(n//tau)
                assert parity or axis or stripe, (n,p,q)
    print("MIDDLE PASS")
    print(dict(sorted(counts.items())))
    print("Explicit exceptions:", sorted(seen))
    damaged = [0, 2, 3, 6]
    try:
        check_exception(7, 1, 2, damaged, EXCEPTIONS[(7, 1, 2)][1])
    except AssertionError:
        print("Mutant rejected: a changed selected vertex breaks induced degree two.")
    else:
        raise AssertionError("incorrect explicit witness accepted")
    print("PASS")

if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Assertions must be enabled")
    main()
