"""Compute exact eventual cardinalities for arbitrary repeated-gap blocks.
A polynomial is represented as (linear coefficient, constant coefficient).
Tuples compare lexicographically, which is exactly their eventual ordering.
"""
from collections import defaultdict
from itertools import product
import random


def add(a, b): return (a[0]+b[0], a[1]+b[1])
def sub(a, b): return (a[0]-b[0], a[1]-b[1])


def eventual_union_length(intervals):
    """Eventual union length of finitely many integer affine intervals."""
    merged=[]
    for lo,hi in sorted(intervals):
        if hi<lo:
            continue
        if not merged or lo>add(merged[-1][1],(0,1)):
            merged.append([lo,hi])
        else:
            merged[-1][1]=max(merged[-1][1],hi)
    total=(0,0)
    for lo,hi in merged:
        total=add(total,add(sub(hi,lo),(0,1)))
    return total


def eventual_cardinality(d,L,P,R,sign):
    assert d>0 and sign in (1,-1)
    # Triple (fixed residue representative, low index, high index).
    components=[(x,(0,0),(0,0)) for x in L]
    components += [(x,(0,0),(1,-1)) for x in P]
    components += [(x,(1,0),(1,0)) for x in R]
    groups=defaultdict(list)
    for (r,l,u),(s,v,w) in product(components,repeat=2):
        offset=r+sign*s
        quotient,residue=divmod(offset,d)
        lo,hi=(add(l,v),add(u,w)) if sign==1 else (sub(l,w),sub(u,v))
        groups[residue].append((add(lo,(0,quotient)),add(hi,(0,quotient))))
    total=(0,0)
    for intervals in groups.values():
        total=add(total,eventual_union_length(intervals))
    return total


def block_coefficients(A,i,j):
    """Consecutive gaps i,...,j-1; 0<=i<j<len(A)."""
    A=sorted(set(A)); assert 0<=i<j<len(A)
    d=A[j]-A[i]
    L=[x-A[i] for x in A[:i]]
    P=[x-A[i] for x in A[i:j]]
    R=[x-A[j] for x in A[j:]]
    plus=eventual_cardinality(d,L,P,R,1)
    minus=eventual_cardinality(d,L,P,R,-1)
    delta=sub(plus,minus)
    return {'plus':plus,'minus':minus,'defect':delta,'interior':delta>(0,0)}


def repeat_set(A,i,j,k):
    A=sorted(set(A));d=A[j]-A[i]
    return set(A[:i])|{x+d*t for x in A[i:j] for t in range(k)}|{x+(k-1)*d for x in A[j:]}


def census():
    A=[0,1,3,4,9,10,12,13,16,19,20,21,22]
    assert block_coefficients(A,4,5)['defect']==(0,2)
    rng=random.Random(92026)
    checked=0
    for _ in range(300):
        A=sorted(rng.sample(range(21),rng.randrange(2,9)))
        i=rng.randrange(len(A)-1);j=rng.randrange(i+1,len(A))
        coeff=block_coefficients(A,i,j)
        # At k=80, endpoint offsets in these tiny source sets are much
        # smaller than k; all eventual comparisons have stabilized.
        for k in (80,81):
            X=repeat_set(A,i,j,k)
            plus={x+y for x in X for y in X}
            minus={x-y for x in X for y in X}
            assert len(plus)==coeff['plus'][0]*k+coeff['plus'][1]
            assert len(minus)==coeff['minus'][0]*k+coeff['minus'][1]
            checked+=1
    print(f'{checked} exact random-pattern coefficient checks, no discrepancies.')
    print('Singleton example:',block_coefficients(A=[0,1,3,4,9,10,12,13,16,19,20,21,22],i=4,j=5))


if __name__=='__main__': census()
