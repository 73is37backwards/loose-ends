from itertools import combinations
from collections import Counter, deque
from math import comb

def words(n,k):
 return [sum(1<<a for a in x) for x in combinations(range(n),k)]

def dist(x,y):
 return (x & ~y).bit_count()

def beta(n,k,r,C):
 return n==2*k and all(c.bit_count()==k for c in C) and len(C)==len(set(C)) and all(dist(x,y)>=2*r for x,y in combinations(C,2)) and all(sum((x&c).bit_count()>=k-r for c in C)==1 for x in words(n,k-1))

def phi(k,r):
 return sum(comb(k-1,j)*comb(k+1,j+1) for j in range(r))

def odd_check(k,r,C):
 n=2*k; U=(1<<n)-1; p=1<<(n-1)
 P={c ^ p for c in C if c&p}; V=words(n-1,k-1)
 assert all(U^c in C for c in C)
 adj={x:[y for y in V if not x&y] for x in V}
 for x in V:
  ds={x:0}; q=deque([x])
  while q:
   y=q.popleft()
   for z in adj[y]:
    if z not in ds: ds[z]=ds[y]+1;q.append(z)
  assert all((ds[y]<=2*r-1)==(dist(x,y)<r or (x&y).bit_count()<r) for y in V)
  assert sum(ds[y]<=2*r-1 for y in P)==1
  assert sum(ds[y]<=2*r-1 for y in V)==phi(k,r)
 assert len(C)==2*len(P)
 assert len(C)*phi(k,r)==comb(n,k)
 return len(V)**2

def quotient_check(k,r,C):
 V=words(2*k,k); nh={x:[y for y in V if dist(x,y)==1] for x in V}
 layers={x:min(dist(x,c) for c in C) for x in V}
 assert set(layers.values())==set(range(r+1))
 for x in V:
  i=layers[x]; h=Counter(layers[y] for y in nh[x])
  expected=Counter()
  if i<r:
   if i: expected[i-1]=i*i
   expected[i]=2*i*(k-i)
   expected[i+1]=(k-i)**2
  else:
   expected[i-1]=k*r; expected[i]=k*k-k*r
  assert all(h[j]==expected[j] for j in range(r+1))
  f=Counter(dist(x,c) for c in C)
  assert k==k*sum(f[j] for j in range(r))+r*f[r]
 return len(V)

pairs=0; inc_tests=0
for k in range(1,6):
 V=words(2*k,k); nh={x:[y for y in V if dist(x,y)==1] for x in V}
 for x in V:
  for z in V:
   d=dist(x,z); h=Counter(dist(y,z) for y in nh[x])
   assert all(h[j]==(d*d if d==j+1 else 0)+(2*d*(k-d) if d==j else 0)+((k-d)**2 if d+1==j else 0) for j in range(k+1))
   pairs+=1
  # Exhaust inclusion functions through level k for k<=4; for k=5 check all levels for a fixed representative x.
  if k<=4 or x==V[0]:
   for j in range(k+1):
    for S in words(2*k,j):
     lhs=sum(S&~y==0 for y in nh[x]); inc=(S&~x==0)
     lower=sum(((S^(1<<a))&~x)==0 for a in range(2*k) if S&(1<<a))
     assert lhs==((k-j)**2-j)*inc+(k-j+1)*lower
     inc_tests+=1
print(f'Johnson pair-shell recurrences: {pairs}; inclusion triangular identities: {inc_tests}: PASS')

cases=[]
for r in range(1,4):
 k=2*r; C=[(1<<k)-1,((1<<(2*k))-1)^((1<<k)-1)]
 cases.append((k,r,C))
# Affine hyperplanes of F_2^3 form the nontrivial balanced beta(1) Steiner system S(3,4,8).
C=[sum(1<<x for x in range(8) if ((a&x).bit_count()%2)==b) for a in range(1,8) for b in range(2)]
cases.append((4,1,C))
qcount=ocount=0
for k,r,C in cases:
 assert beta(2*k,k,r,C)
 qcount+=quotient_check(k,r,C)
 ocount+=odd_check(k,r,C)
 assert not beta(2*k,k,r,C[:-1])
 assert not all((dist(x,c)<r) for x in words(2*k-1,k-1) for c in [C[0]])
print(f'4 actual balanced beta designs including S(3,4,8); exact quotient on {qcount} vertices; {ocount} odd graph distance pairs: PASS')
for r in range(1,4):
 k=2*r+1; U=(1<<(2*k))-1; C=[(1<<k)-1,U^((1<<k)-1)]
 assert not beta(2*k,k,r,C)
print('Seven negative controls (deleted block, or too-large k with only complementary pair) PASS')
