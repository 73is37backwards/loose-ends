#!/usr/bin/env python3
"""Exact, dependency-free d=5 radial critical-point certificate. No numerical uniqueness test."""
from fractions import Fraction as F
from math import comb
from functools import reduce
from itertools import zip_longest
def trim(a):
 a=list(a)
 while len(a)>1 and a[-1]==0:a.pop()
 return a
def add(a,b):return trim(x+y for x,y in zip_longest(a,b,fillvalue=0))
def sc(c,a):return trim(c*x for x in a)
def sub(a,b):return add(a,sc(-1,b))
def mul(a,b):
 z=[0]*(len(a)+len(b)-1)
 for i,x in enumerate(a):
  for j,y in enumerate(b):z[i+j]+=x*y
 return trim(z)
def power(a,k):return reduce(mul,[a]*k,[1])
def deriv(a):return trim([i*a[i] for i in range(1,len(a))] or [0])
def at(a,x):return reduce(lambda v,c:v*x+c,reversed(a),0)
def divexact(a,b):
 r=list(map(F,a));q=[0]*max(1,len(a)-len(b)+1)
 while len(r)>=len(b) and any(r):
  i=len(r)-len(b);q[i]=r[-1]/b[-1]
  r=sub(r,[0]*i+sc(q[i],b))
 assert not any(r)
 return trim(q)
one,q=[1],[0,1]
d=5
Q=sub(one,power(q,d))
# Integrate the radial triangle q≤r≤s≤1, using M5(r/s)=1+2(r/s)^2/5−(r/s)^4/35.
N=[0]
for j,c in enumerate([F(1),F(2,5),F(-1,35)]):
 term=sub(sc(F(1,2*d+1),sub(one,power(q,2*d+1))),
     sc(F(1,d+1-2*j),mul(power(q,d+2*j),sub(one,power(q,d+1-2*j)))))
 N=add(N,sc(c*F(2*d*d,d+2*j),term))
# V0 (unrescaled shell's distance variance)= 5 P/(480249 A^4), A=(1−q^5)/(1−q).
A=[1]*5
B=sub(sc(F(10,7),mul(sub(one,power(q,7)),power(Q,3))),power(N,2))
P=divexact(sc(F(480249,5),B),power(sub(one,q),4))
assert all(c>0 and c.denominator==1 for c in P)
# Reduced derivative sign H=(1−q^5)V0'+2q^4V0 = −10q^4 D/(43659 A^4).
rootnum=add(mul(Q,sub(mul(deriv(P),A),sc(4,mul(P,deriv(A))))),sc(2,mul(power(q,4),mul(P,A))))
D=divexact(sc(-F(43659*5,10*480249),rootnum),mul(power(q,4),A))
assert len(D)==17
bern=[sum(D[j]*comb(16-j,k-j) for j in range(k+1)) for k in range(17)]
assert all(x>0 for x in bern[:5]) and all(x<0 for x in bern[5:])
lo,hi=F(2293197770759,10**13),F(2293197770760,10**13)
assert at(D,lo)>0 and at(D,hi)<0
assert at(D,F(1,5))>0 and at(D,F(1,4))<0
# Negative control: reverse the constant term; the exact one-sign-change pattern must fail.
bad=D[:];bad[0]=-bad[0]
beta_bad=[sum(bad[j]*comb(16-j,k-j) for j in range(k+1)) for k in range(17)]
assert not (all(x>0 for x in beta_bad[:5]) and all(x<0 for x in beta_bad[5:]))
print('exact P coefficients (ascending):',*[int(x) for x in P]);print('exact D coefficients:',*[int(x) for x in D])
print('Mobius coefficients:',*[int(x) for x in bern]);print('unique optimizer:',lo,'< q <',hi,'; negative control passed')

# Rational enclosure of the optimal variance. Bound the positive monotone factors
# independently: Q decreases, P,A increase; Q**(-2/5) is verified by raising to five.
def rpow_factor_bounds(t,den=10**18):
 Q=1-t**5
 def cmp(k):return (F(k,den)**5)*Q**2
 low,high=0,2*den
 while high-low>1:
  mid=(low+high)//2
  if cmp(mid)<=1:low=mid
  else:high=mid
 assert cmp(low)<=1<=cmp(high)
 return F(low,den),F(high,den)
lowf,_=rpow_factor_bounds(lo)
_,highf=rpow_factor_bounds(hi)
vlow=F(5,480249)*lowf*at(P,lo)/at(A,hi)**4
vhigh=F(5,480249)*highf*at(P,hi)/at(A,lo)**4
assert F(95926637361,10**12)<vlow<vhigh<F(95926637362,10**12)
vball=F(5,480249)*P[0]
assert vhigh<vball
print('optimal volume-|B5| variance: 0.095926637361 < optimum < 0.095926637362')
