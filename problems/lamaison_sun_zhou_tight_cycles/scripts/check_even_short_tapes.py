#!/usr/bin/env python3
"""Independent exact sanity checks for the even k, length k+2 rank orders.

Run without arguments. Expected: PASS 353650, followed by NEGATIVE PASS.
The mutated order is still a valid permutation but has incorrect rank changes.
This finite check is not the proof for arbitrary k or lengths.
"""

def tape(P):
 n=len(P);k=n-2
 assert sorted(P)==list(range(1,n+1))
 out=[]
 for i,p in enumerate(P):
  q=P[(i-2)%n]; y=P[(i-1)%n]
  out.append((p-(p>q)-(p>y),q-(q>p)-(q>y)))
 return out

def endpoint(m,a,s):
 A=[i+1 if i<a else m+i+1 for i in range(m)]
 B=[a+1+(i-s)%m for i in range(m)]
 return [j for i in range(m) for j in (A[i],B[i])]

def general(m,j,a,s):
 n=2*m;b=m-a;c=m-j+a
 A=[i+1 if i<a else j+m-i for i in range(m)]
 B=[n-u if (u:=(i-s)%m)<c else a+1+u-c for i in range(m)]
 return [z for i in range(m) for z in (A[i],B[i])]

def diag_run(T,start,end):
 n=len(T); vals=[T[i%n] for i in range(start+1,end)]
 assert all(a==b for a,b in vals), (start,end,vals)
 assert len(set(vals))==len(vals), (start,end,vals)
 return len(vals)
N=0
for m in range(10,81):
 k=2*m-2
 for a in range((m+2)//3,2*m//3+1):
  s=a//2;T=tape(endpoint(m,a,s))
  assert [(i,x) for i,x in enumerate(T) if x[0]!=x[1]]==[(0,(1,k)),(2*s+1,(a,m+a-2)),(2*a,(m+a-1,a))],(m,a,T)
  for e,f in ((0,2*s+1),(2*s+1,2*a),(2*a,2*m)):diag_run(T,e,f)
  assert T[2]==(1,1)
  N+=1
 for h in range(2,min(6,m//4)):
  for j in range(2,k):
   for a in range(max(1,j-min(m,j)+2*(h+1)),min(m,j)-2*(h+1)+1):
    b=m-a;c=m-j+a;s=max(a,j-a)+h+1;t=s-j+a
    assert 0<t<a<s<m
    T=tape(general(m,j,a,s))
    assert [(i,x) for i,x in enumerate(T) if x[0]!=x[1]]==[(0,(1,j)),(2*t+1,(a,j+b-1)),(2*a,(j+b-2,a)),(2*s+1,(k,j))],(m,j,a,s,T)
    for e,f in ((0,2*t+1),(2*t+1,2*a),(2*a,2*s+1),(2*s+1,2*m)): assert diag_run(T,e,f)>=2*h,(e,f,h)
    N+=1
 for j in range(2,k-1):
  a=max(1,j-m+2);b=m-a;c=m-j+a;s=m-2;t=c-2
  T=tape(general(m,j,a,s)); expected=2*s+1
  assert T[0]==(1,j)
  assert T[expected]==(k,j)
  assert T[expected+1][0]==T[expected+1][1]
  assert T[expected+2]==(k,k)
  assert all((u<k and v<k) for i,(u,v) in enumerate(T) if i!=expected and u!=v),(m,j,T)
  assert sum(u!=v for u,v in T)<=4
  N+=1
 P=[z for i,z in zip(range(1,m+1),[2*m-2,2*m,2*m-1]+list(range(2*m-3,m,-1))) for z in (i,z)]
 T=tape(P)
 assert T[3]==(k,k-1) and T[4][0]==T[4][1] and T[5]==(k,k)
 assert all(u<k and v<k for i,(u,v) in enumerate(T) if i!=3 and u!=v)
 N+=1
print('PASS',N)

# Negative control: swap two adjacent ranks in a valid endpoint order.
P = endpoint(10, 4, 2)
expected = [(0, (1, 18)), (5, (4, 12)), (8, (13, 4))]
assert [(i, x) for i, x in enumerate(tape(P)) if x[0] != x[1]] == expected
P[0], P[1] = P[1], P[0]
assert sorted(P) == list(range(1, 21))
assert [(i, x) for i, x in enumerate(tape(P)) if x[0] != x[1]] != expected
print("NEGATIVE PASS")
