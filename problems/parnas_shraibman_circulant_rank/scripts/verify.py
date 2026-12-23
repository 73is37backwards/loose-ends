#!/usr/bin/env python3
"""Independent exact matrix checks; universal result is proved separately."""
from itertools import combinations
from fractions import Fraction

def rank(A):
    B=[list(map(Fraction,row)) for row in A]; n=len(B); m=len(B[0]); r=0
    for j in range(m):
        pivot=next((i for i in range(r,n) if B[i][j]),None)
        if pivot is None: continue
        B[r],B[pivot]=B[pivot],B[r]; t=B[r][j]
        for i in range(r+1,n):
            c=B[i][j]/t
            if c:
                for k in range(j,m): B[i][k]-=c*B[r][k]
        r+=1
        if r==n: break
    return r

def build(h,flip):
    def B(i,j):
        if i==j:return 1
        return (1 if i<j else -1)*(-1 if flip and {i,j}=={h-3,h-1} else 1)
    return [[int((a==b)==(B(i,j)>0)) for j in range(h) for b in range(2)] for i in range(h) for a in range(2)]

def circ(h):
    return [[int((j-i)%(2*h)<h) for j in range(2*h)] for i in range(2*h)]

def intersect_count(A,h):
    masks=[sum(x<<j for j,x in enumerate(row)) for row in A]
    return sum((x&y).bit_count()==h-1 for x,y in combinations(masks,2))

for h in range(4,101):
    n=2*h; A=build(h,True); C=circ(h)
    assert all(sum(row)==h for row in A)
    assert all(sum(col)==h for col in zip(*A))
    assert all(A[i][i] and not(A[i][j] and A[j][i]) for i in range(n) for j in range(n) if i!=j)
    assert len(set(map(tuple,A)))==n and len(set(zip(*A)))==n
    assert intersect_count(A,h)==2*(h-4)
    assert intersect_count(C,h)==intersect_count(list(zip(*C)),h)==2*h
    if h<=18:
        assert rank(A)==rank(C)==h+1
# Two-by-two edge case (if the original question is read literally outside its n>=4 setting).
A=[[1,1],[0,1]]; assert rank(A)==2 and sum(map(sum,A))==3
# Negative control, unflipped sign pattern gives the circulant count.
assert intersect_count(build(8,False),8)==16
print('97 sizes 2h from 8 to 200: isolation, row/column counts, distinctness, and inequivalence; 15 paired exact rational ranks; n=2 case and mutant checked')
