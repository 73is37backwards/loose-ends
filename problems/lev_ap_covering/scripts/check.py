"""Finite checks for the lattice--progression correspondence and range stability."""
from itertools import combinations, product
from fractions import Fraction
from random import Random

def reach(v):
    return max(0,*v)-min(0,*v)

def ap_span(p,a,t):
    """Minimum span at fixed dilation t: remove the largest circular gap."""
    b=sorted((t*x)%p for x in (0,*a))
    return p-max((y-x for x,y in zip(b,b[1:]+[b[0]+p])))

def lift_span(p,a,t):
    """Exhaust representatives in (-p,p); optimum span is <p."""
    b=[t*x%p for x in a]
    return min(reach(v) for v in product(*[(r,r-p) for r in b]))

def matvec(M,z):
    return [sum(x*y for x,y in zip(row,z)) for row in M]

def critical_ok(z,span=reach):
    """Check one nonzero integer z against the critical lattice."""
    y=[x+sum(z) for x in z]
    return sum(y)==(len(z)+1)*sum(z) and span(y)>=2

def main():
    checks=0
    for p in (5,7,11,13,17,19,23,29,31):
        for d in range(1,min(4,p-1)+1):
            # Translation/scaling normalization makes 0,1 members.
            for rest in combinations(range(2,p),d-1):
                a=(1,*rest)
                for t in range(1,p):
                    assert ap_span(p,a,t)==lift_span(p,a,t),(p,a,t)
                    checks+=1
                best=min(ap_span(p,a,t) for t in range(1,p))
                assert 1<=best<p
    print("Fixed-dilation circular-window/lift checks:",checks)
    cnt=0
    for d in range(1,8):
        for z in product(range(-2,3),repeat=d):
            if not any(z): continue
            assert critical_ok(z),z
            cnt+=1
    print("Critical lattice checks:",cnt)
    rng=Random(627)
    cnt=0
    for d in range(2,9):
        for _ in range(500):
            s=Fraction(rng.randrange(50,150))
            eps=Fraction(rng.randrange(1,11),10)
            # M is integral. Small error is forced by the integer tolerance.
            tol=int(eps*s/(8*d))
            M=[[int(s*((i==j)+1))+rng.randint(-tol,tol) for j in range(d)] for i in range(d)]
            z=[rng.randrange(-7,8) for _ in range(d)]
            if not any(z): z[0]=1
            x=matvec(M,z)
            assert all(abs(Fraction(M[i][j],s)-((i==j)+1))<=eps/(8*d)
                       for i in range(d) for j in range(d))
            assert Fraction(reach(x),s) >= 2*(1-eps)
            cnt+=1
    print("Perturbed integer basis checks:",cnt)
    # Negative control: a span that forgets the zero coordinate must be rejected.
    assert not critical_ok((1,1,1),span=lambda v: max(v)-min(v))
    print("Missing-zero-coordinate mutant rejected.")
    print("All checks passed.")
if __name__=="__main__": main()
