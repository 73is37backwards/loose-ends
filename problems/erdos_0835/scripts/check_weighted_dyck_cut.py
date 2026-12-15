"""Exact Dyck-cut controls (Python 3.10+, standard library).

Checks k=2,4,6 and prints the exact prediction budget, including 7,942,360 at k=16.
The k=4 control must not reach the zero-defect target.
"""
from fractions import Fraction as F
from collections import Counter, defaultdict
from itertools import combinations as combinations
from functools import lru_cache
from math import comb as C, gcd
def mask(A):return sum(1<<x for x in A)
def D(k):
 return [mask(A) for A in combinations(range(2*k),k) if all(x<=2*i for i,x in enumerate(A))]
def dist(x,y):return (x^y).bit_count()//2
def swap(x,idx):
 return x ^ (3<<idx) if (x>>idx)&3 in (1,2) else x
def basis(k):
 p=k+1; XX=D(k); index={x:i for i,x in enumerate(XX)}; data=[]
 for i,x in enumerate(XX):
  if i==0: data.append(({0:1},1,F(p)));continue
  j=next(j for j in range(2*k-1) if (x>>j)&3==2)
  L=2*(x&((1<<j)-1)).bit_count()-j+1
  assert L>=2
  y=swap(x,j)
  w,den,norm=data[index[y]]
  v=Counter(w)
  for a,t in w.items():v[index[swap(XX[a],j)]]+=L*t
  den*=L;g=gcd(den,*v.values());v={a:t//g for a,t in v.items()}
  assert v[i]==den//g and max(v)==i
  data.append((v,den//g,norm*F(L*L,L*L-1)))
 return XX,data
def gram(k):
 XX,data=basis(k)
 m=len(XX)
 h=[[F(0)]*m for i in XX]
 for v,d,n in data:
  for i,t in v.items():
   r=n*t/(d*d)
   for j,w in v.items():
    if j<=i:h[i][j]+=w*r
 for i in range(m):
  for j in range(i+1):
   assert h[i][j].denominator==1 and h[i][j]>0
   h[i][j]=h[j][i]=int(h[i][j])
 den=1
 for d in range(k+1):den=den*C(k,d)//gcd(den,C(k,d))
 R=[[(-1)**dist(x,y)*(den//C(k,dist(x,y))) for y in XX] for x in XX]
 assert all(sum(a*b for a,b in zip(u,v))==int(i==j)*(k+1)*den
            for i,u in enumerate(R) for j,v in enumerate(h))
 return XX,h
def small(k):
 XX,h=gram(k);m=len(XX);p=k+1
 whole=(1<<m)-1
 costs=[0]*(1<<m)
 for a in range(1,1<<m):
  bit=a&-a;i=bit.bit_length()-1;r=a^bit
  costs[a]=costs[r]+sum(h[i][j] for j in range(i+1,m) if r>>j&1)
 @lru_cache(None)
 def opt(a,r):
  if r==1 or a==0:return costs[a],1,[a]
  b=a&-a;left=a^b;sub=left;best=float('inf');num=0;arg=[]
  while True:
   t=opt(left^sub,r-1)
   v=costs[sub|b]+t[0]
   if v<best: best=v;num=t[1];arg=[sub|b]+t[2]
   elif v==best:num+=t[1]
   if sub==0:break
   sub=(sub-1)&left
  return best,num,arg
 target=(k*m+sum(map(sum,h))//p-sum(h[i][i] for i in range(m)))//2
 result=opt(whole,p)
 print("DP optimum",k,m,target,result, "signed squared excess",2*(result[0]-target))
 assert (target,result[0],result[1])==({2:(0,0,1),4:(96,100,206)})[k]
 allowed=[sum(1<<j for j in range(i) if dist(XX[i],XX[j])==1) for i in range(m)]
 def prop(i,ns):
  if i==m:return Counter({0:1})
  ans=Counter()
  for c in range(min(p,len(ns)+1)):
   old=ns[c] if c<len(ns) else 0
   if allowed[i]&old:continue
   new=ns[:c]+(old|(1<<i),)+ns[c+1:]
   incr=sum(h[i][j] for j in range(i) if old>>j&1)
   for cost,n in prop(i+1,new).items(): ans[cost+incr]+=n
  return ans
 print("proper",prop(0,()))
def sixcheck():
 # Stars U_5 on the first eleven sites after folding over designated point 11: S(4,5,11).
 # Fix a pair (0,1), impose affine STS(9) on {2,...,10}
 k=6;p=7
 stars=list(combinations(range(11),4))
 idx={mask(S):i for i,S in enumerate(stars)}
 V=[mask(S) for S in combinations(range(11),5)]
 N=len(V)
 cols=[sum(1<<idx[b^(1<<j)] for j in range(11) if b>>j&1) for b in V]
 lists=[sum(1<<j for j,c in enumerate(cols) if c>>i&1) for i in range(len(stars))]
 elim=[sum(1<<j for j,c in enumerate(cols) if c&b) for b in cols]
 def line(B):
  return all(sum((u-2)//d for u in range(2,11) if B>>u&1)%3==0 for d in [1,3])
 selected=tuple(i for i,B in enumerate(V) if B&3==3 and line(B))
 assert len(selected)==12
 todo=(1<<len(stars))-1;live=(1<<N)-1
 for i in selected:
  assert live>>i&1
  todo^=cols[i];live&=~elim[i]
 calls=[0]
 def dfs(R,L,Q):
  calls[0]+=1
  if not R:
   yield Q;return
  t=R;best=None;n=999
  while t:
   x=t&-t;t^=x
   a=lists[x.bit_length()-1]&L;b=a.bit_count()
   if not b:return
   if b<n:
    n=b;best=a
    if n==1:break
  while best:
   x=best&-best;best^=x;j=x.bit_length()-1
   yield from dfs(R^cols[j],L&~elim[j],Q+(j,))
 all0=list(dfs(todo,live,selected))
 print("calls",calls[0],"normalized designs",len(all0),flush=True)
 total=(1<<12)-1
 def expand(Q):
  bb=[V[i]|(1<<11) for i in Q]
  return frozenset(bb+[total^b for b in bb])
 def generate(seed):
  seen={seed};q=[seed]
  for a in q:
   for j in range(11):
    b=frozenset(swap(t,j) for t in a)
    if b not in seen:seen.add(b);q.append(b)
  return q
 seed=expand(all0[0]);orbit=generate(seed)
 assert len(seed)==132
 assert all(sum(1 for b in seed if mask(t)&b==mask(t))==1 for t in combinations(range(12),5))
 print("orbit",len(orbit),flush=True)
 assert {expand(Q) for Q in all0}.issubset(set(orbit))
 XX,H=gram(k);m=len(XX)
 hsum=sum(map(sum,H)); H1=list(map(sum,H));basisIndex={b:i for i,b in enumerate(XX)}
 prof=[tuple(basisIndex[b] for b in a if b in basisIndex) for a in orbit]
 assert len({frozenset(v) for v in prof})==len(prof)
 def inner(v,w):
  return (p*m+hsum)//(p*p)+sum(H[i][j] for i in v for j in w)-(sum(H1[i] for i in v)+sum(H1[j] for j in w))//p
 assert (p*m+hsum)%(p*p)==0
 assert all(a%p==0 for a in H1)
 assert all(inner(v,v)==m for v in prof)
 d=[i for i,v in enumerate(prof) if inner(v,prof[0])==0]
 print("mates",len(d),flush=True)
 tally=Counter(inner(prof[i],prof[j]) for i,j in combinations(d,2))
 print("intersections among mates",tally)
 assert tally==Counter({12:6336,36:3960})
 assert all(inner(prof[i],prof[j])==len(orbit[i]&orbit[j]) for i,j in combinations(d,2))
def mistakes(k):
 a={0:F(1)}
 for t in range(2*k):
  d=defaultdict(F)
  for h,v in a.items():
   if h<2*k-1-t:d[h+1]+=v
   if h>0:d[h-1]+=v*F(h,h+1)
  a=d
 if k<=6:assert a[0]==sum(1/n for w,e,n in basis(k)[1])
 m=C(2*k,k)//(k+1)
 print('mistakes',k,m,int(2*k*a[0]),float(2*k*a[0]/m))
if __name__=="__main__":
 for k in (2,4):small(k)
 sixcheck()
 for k in (2,4,6,16,18,22,100):mistakes(k)
