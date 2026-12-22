"""Finite corroboration of lifted zero-sum theorem and the signed-count lemma.
All computations use ordinary modular addition and labelled subsets."""
from itertools import combinations, product
from random import Random

rng = Random(20261222)

def add(a,b,n):
    return tuple((x+y)%n for x,y in zip(a,b))

def signed_count(seq,p,q,r):
    coeff={(0,)*r:1}
    for v in seq:
        new=coeff.copy()
        for x,c in coeff.items():
            y=add(x,v,q)
            new[y]=(new.get(y,0)-c)%p
        coeff={x:c for x,c in new.items() if c}
    return coeff

def sums(seq,n,r):
    S={(0,)*r}
    for x in seq:
        S|={add(s,x,n) for s in S}
    return S

def random_seq(m,q,r,mod):
    vals=[]
    while len(vals)<m:
        v=tuple(rng.randrange(mod) for _ in range(r))
        if any(x%q for x in v): vals.append(v)
    return vals

def good(seq,q,r):
    S={(0,)*r}
    for v in seq:
        new={add(x,v,q*q) for x in S}
        if any(any(x) and all(t%q==0 for t in x) for x in new):
            return True
        S|=new
    return False

threshold_tests = lower_tests = maximal_tests = nilpotent_tests = 0
for p,e in [(2,1),(3,1),(2,2),(5,1),(7,1),(2,3),(3,2),(2,4),(5,2)]:
    q=p**e
    for r in range(1,4 if q<=9 else 3):
        D=r*(q-1)
        # Direct lower construction at the exact boundary.
        L=[]
        for j in range(r):
            e_j=tuple(int(i==j) for i in range(r))
            L += [e_j]*(q-1)+[tuple(-v for v in e_j)]*(q-1)
        assert len(L)==2*D and not good(L,q,r)
        lower_tests += 1
        for _ in range(20):
            A=random_seq(2*D+1,q,r,q*q)
            assert good(A,q,r)
            threshold_tests+=1
        for _ in range(12):
            A=random_seq(D+1,q,r,q)
            assert not signed_count(A,p,q,r)
            nilpotent_tests+=1
        for _ in range(12):
            A=random_seq(min(9,2*D+1),q,r,q)
            universe=set(range(len(A)))
            found=False
            for k in range(min(D,len(A)),-1,-1):
                for B in combinations(range(len(A)),k):
                    coeff=signed_count([A[i] for i in B],p,q,r)
                    if coeff.get((0,)*r,0):
                        found=True
                        break
                if found: break
            assert found
            C=universe-set(B)
            c0=coeff[(0,)*r]
            for t in sums([A[i] for i in C],q,r):
                assert coeff.get(tuple(-x%q for x in t),0)==c0
            maximal_tests+=1
print({'sharp_lower_examples':lower_tests,'random_threshold_examples':threshold_tests,
       'nilpotence_checks':nilpotent_tests,'maximal_adjustment_checks':maximal_tests})
