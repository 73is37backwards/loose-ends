"""Independent finite-residue tests for the arbitrary-polynomial decision criterion.
All modular arithmetic is on positive integers or their residues mod the count T.
"""
from functools import lru_cache
from itertools import permutations
from math import gcd, prod
import random


@lru_cache(maxsize=None)
def factor(n):
    factors = []
    p = 2
    while p*p <= n:
        if n % p == 0:
            e = 0
            while n % p == 0:
                e += 1
                n //= p
            factors.append((p, e))
        p += 1
    if n > 1:
        factors.append((n, 1))
    return tuple(factors)


@lru_cache(maxsize=None)
def divisors(n):
    d = [1]
    for p, e in factor(n):
        d = [i*p**j for i in d for j in range(e+1)]
    return sorted(d)


def gcd_step(u):
    return gcd(*(p-1 for p, e in factor(u))) if u>1 else 0


@lru_cache(None)
def units(t):
    return tuple(x for x in range(t) if gcd(x, t) == 1)


def valuations(t):
    bases = [p for p, _ in factor(t)]
    def walk(i, h, a, es):
        if i == len(bases):
            yield h, a, es
            return
        p = bases[i]
        for d in divisors(t//h):
            yield from walk(i+1, h*d, a*pow(p,d-1,t)%t, es+(d-1,))
    return walk(0, 1, 1 % t, ())


def predicted_residues(t, only_infinite=False):
    return {a*pow(x, gcd_step(t//h), t)%t
            for h,a,_ in valuations(t)
            if not only_infinite or h<t
            for x in units(t)}


@lru_cache(None)
def partitions(n, lower=2):
    if n == 1:
        return ((),)
    result = []
    for d in divisors(n):
        if d >= lower:
            result.extend((d,)+rest for rest in partitions(n//d, d))
    return tuple(result)


@lru_cache(None)
def unit_powers(t, e):
    return {pow(x,e,t) for x in units(t)}


def partition_residues(t):
    # Independent parametric enumeration: take every multiplicative partition,
    # choose any subset of T-primes to use as actual bases at distinct slots,
    # and for the remaining slots independently choose any unit to that power.
    # A finite DP merges equivalent partial residue choices.
    ps = tuple(p for p,_ in factor(t))
    out = set()
    infinite = set()
    for part in partitions(t):
        states = {0: {1%t}}
        for d in part:
            new = {}
            powers = unit_powers(t,d-1)
            for mask, rs in states.items():
                new.setdefault(mask,set()).update(a*b%t for a in rs for b in powers)
                for i,p in enumerate(ps):
                    if mask & (1<<i) == 0:
                        v = pow(p,d-1,t)
                        new.setdefault(mask|1<<i,set()).update(a*v%t for a in rs)
            states = new
        for mask, vals in states.items():
            out.update(vals)
            if mask.bit_count() < len(part):
                infinite.update(vals)
    return out, infinite


def predicted_finite_values(t):
    ps=[p for p,e in factor(t)]
    return {prod(p**e for p,e in zip(ps,es))
            for h,a,es in valuations(t) if h==t}


def partition_finite_values(t):
    ps=[p for p,e in factor(t)]
    return {prod(p**(d-1) for p,d in zip(assigned,part))
            for part in partitions(t)
            for assigned in permutations(ps,len(part))}


def evaluate(coeffs, a, t):
    z = 0
    for v in reversed(coeffs):
        z = (z*a+v)%t
    return z


def isprime(n):
    return n >= 2 and factor(n) == ((n,1),)


def prime_in_class(a, t, B):
    assert gcd(a,t) == 1
    b = B+1+((a-B-1)%t)
    while not isprime(b):
        b += t
    return b


def bez(a,b):
    if b == 0:
        return a,1,0
    d,r,s=bez(b,a%b)
    return d,s,r-a//b*s


def prime_power_bases(T, U, x, B=1):
    if U == 1:
        return 1, ()
    Qs=[p for p,e in factor(U)]
    d=0; c=[]
    for q in Qs:
        d,y,z=bez(d,q-1)
        c=[y*w for w in c]+[z]
    assert d==gcd_step(U)
    b=1
    entries=[]
    for q,v in zip(Qs,c):
        p=prime_in_class(pow(x,v,T), T, B)
        B=p
        b *= p**(q-1)
        entries.append((p,q-1))
    h=U//prod(Qs)
    if h>1:
        p=prime_in_class(1,T,B)
        b*=p**(h-1)
        entries.append((p,h-1))
    assert prod(e+1 for _,e in entries) == U and b%T==pow(x,d,T)
    return b,tuple(entries)


def main():
    rng=random.Random(137)
    cases=0
    witness_count=0
    polynomial_count=0
    negative_count=0
    finite_only=0
    infinite_count=0
    mut_nonunit=0
    mut_no_count=0
    for T in range(1,501):
        a=predicted_residues(T)
        ai=predicted_residues(T, only_infinite=True)
        b,bi=partition_residues(T)
        assert a==b, (T,a-b,b-a)
        assert ai==bi, (T,ai-bi,bi-ai)
        af=predicted_finite_values(T)
        bf=partition_finite_values(T)
        assert af==bf, (T,af-bf,bf-af)
        cases+=1
        for Q in ([],[1],[-1],[0,1],[1,-1,1],[0,0,0]):
            assert any(evaluate(Q,z,T)==0 for z in a) == any(evaluate(Q,z,T)==0 for z in b)
            assert any(evaluate(Q,z,T)==0 for z in ai) == any(evaluate(Q,z,T)==0 for z in bi)
            polynomial_count+=1
        for _ in range(200):
            coeffs=[rng.randrange(-9,10) for _ in range(rng.randrange(1,8))]
            expected=any(evaluate(coeffs,z,T)==0 for z in b)
            actual=any(evaluate(coeffs,z,T)==0 for z in a)
            assert expected==actual
            polynomial_count+=1
            negative_count += not actual
            expected_inf=any(evaluate(coeffs,z,T)==0 for z in bi)
            actual_inf=any(evaluate(coeffs,z,T)==0 for z in ai)
            assert expected_inf==actual_inf
            infinite_count+=actual_inf
            if actual and not actual_inf:
                finite_only+=1
                finite_a={n for n in af if evaluate(coeffs,n,T)==0}
                finite_b={n for n in bf if evaluate(coeffs,n,T)==0}
                assert finite_a==finite_b and finite_a
        if T<=70:
            # One certified prime-factorized positive witness for every achievable residue.
            found = set()
            p_support=[p for p,e in factor(T)]
            for H,A,es in valuations(T):
                U=T//H
                for x in units(T):
                    residue=A*pow(x,gcd_step(U),T)%T
                    if residue in found:
                        continue
                    v,entries=prime_power_bases(T,U,x)
                    n=prod(p**e for p,e in zip(p_support,es))*v
                    full=tuple((p,e) for p,e in zip(p_support,es) if e)+entries
                    assert len({p for p,e in full})==len(full)
                    assert all(isprime(p) and e>0 for p,e in full)
                    assert prod(p**e for p,e in full)==n
                    assert prod(e+1 for _,e in full)==T
                    assert n%T==residue
                    found.add(residue)
                    witness_count+=1
            assert found==a
        # Negative controls for omission of support splitting or count constraint.
        if a != set(unit_powers(T,gcd_step(T))):
            mut_nonunit+=1
        if a != set(range(T)):
            mut_no_count+=1
    assert predicted_residues(1)=={0}
    assert mut_nonunit>0 and mut_no_count>0
    print("counts:",cases,"; coefficient/count tests:",polynomial_count,
          "; random negative cases:",negative_count)
    print("random fibres: positive finite:",finite_only,"; infinite:",infinite_count)
    print("actual positive witnesses covering all residues for T<=70:",witness_count)
    print("mutants rejected: omit nonunit support:",mut_nonunit,
          "; permit arbitrary residue:",mut_no_count)


if __name__=="__main__":
    main()
