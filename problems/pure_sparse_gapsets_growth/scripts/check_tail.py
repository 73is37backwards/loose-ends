#!/usr/bin/env python3
"""Independent finite checks for the nondominant gapset estimates.

These exact rational checks are supplementary only; they do not prove the
asymptotic statement. They test the endpoint count, greedy matching,
factorization of its weighted assignments, and a deliberately invalid
independence claim on overlapping blocks.
"""
from fractions import Fraction
from itertools import product
from collections import Counter

X = Fraction(21, 50)
P = 2*X + X*X
Q = P*P-X*X
S = Fraction(199, 200)


def block(v, n):
    return min(n, v-n)


def all_edges(v, e):
    return [(i, v+e-i) for i in range(e+1, (v+e-1)//2+1)]


def second_edges(v, e):
    return [(i,j) for i,j in all_edges(v,e) if 2*i!=v and 2*j!=v]


def greedy(v, edges):
    unused = list(edges)
    selected = []
    while unused:
        a,b = unused[0]
        selected.append((a,b))
        ends = {block(v,a), block(v,b)}
        new = [(i,j) for i,j in unused if not
               ends.intersection({block(v,i),block(v,j)})]
        assert len(unused)-len(new) <= 3
        unused = new
    return selected


def weight(states):
    return X**sum(2 if z==2 else 1 for z in states)


def omitted(v, n, states):
    return states[block(v,n)-1]==(1 if 2*n<v else 0)


def weighted_valid(v, edges):
    r=(v-1)//2
    return sum(weight(states) for states in product(range(3),repeat=r)
               if all(not(omitted(v,i,states) and omitted(v,j,states))
                      for i,j in edges))


def main():
    # The choice of rational geometric envelope is exact.
    rho = Q/(P*P)
    assert P**6*rho <= S**12
    assert P**6 <= 2*rho*S**12
    cases = 0
    exact = 0
    for v in range(1,151):
        for e in range(1,(v-1)//2+1):
            edges = all_edges(v,e)
            assert len(edges)==(v-e-1)//2
            assert len({n for ij in edges for n in ij})==2*len(edges)
            sec=second_edges(v,e)
            assert len(edges)-len(sec)<=1
            assert all(block(v,i)!=block(v,j) for i,j in sec)
            assert max(Counter(block(v,n) for ij in sec for n in ij).values(),
                       default=0)<=2
            chosen=greedy(v,sec)
            k=len(chosen); r=(v-1)//2
            labels=[block(v,n) for ij in chosen for n in ij]
            assert len(labels)==len(set(labels))==2*k
            assert v<=12*k+12
            rhs=Q**k * P**(r-2*k)
            assert rhs <= 2*S**v
            cases+=1
            if r<=7:
                assert weighted_valid(v,chosen)==rhs
                assert weighted_valid(v,sec)<=rhs
                exact+=1
    # Deliberately use overlapping blocks: the exact product is no longer valid.
    v=9
    overlapping=[(2,8),(3,7)]
    mutant=Q**2
    true=weighted_valid(v,overlapping)
    assert len({block(v,n) for ij in overlapping for n in ij})==3
    assert true!=mutant
    print(f"Anti-diagonal and rational envelope checks: {cases}")
    print(f"Exact assignment-factorization checks: {exact}")
    print(f"Overlapping-block independence mutant rejected: {true} != {mutant}")


if __name__=="__main__":
    main()
