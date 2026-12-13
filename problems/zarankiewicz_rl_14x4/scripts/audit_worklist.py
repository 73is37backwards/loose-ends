"""Cellwise worklist verifier of Chen-Chen arXiv:2609.11093v2, Definition 2.1."""
from collections import Counter,deque
from itertools import combinations


def evaluate(grid):
    m=len(grid)
    if m<6 or any(len(row)!=4 for row in grid): raise ValueError("expect m x 4, m>=6")
    v=sum(grid,[])
    if any(type(x) is not int or x < -1 for x in v): raise ValueError("invalid cell")
    if v.count(0)!=m+6: raise ValueError("nonextremal skeleton")
    if any(sum(v[4*i+c]==v[4*j+c]==0 for c in range(4))>=2 for i,j in combinations(range(m),2)): raise ValueError("C4")
    cnt=Counter(a for a in v if a>0)
    if any(n!=2 for n in cnt.values()): raise ValueError("bad multiplicity")
    g=[x if x>0 else -(i+1) for i,x in enumerate(v)]
    mate={i:next(j for j,y in enumerate(g) if a==y and i!=j) for i,a in enumerate(g) if a>0}
    def pair(i,j):return (i,j) if i<j else (j,i)
    seen=set(); q=deque(); off={}
    def add(p):
        if p not in seen:
            seen.add(p);q.append(p)
    for i,j in combinations(range(4*m),2):
        if v[i]<0 or v[j]<0:continue
        r,c=divmod(i,4);s,d=divmod(j,4)
        if r==s or c==d:add((i,j));continue
        k,l=pair(4*r+d,4*s+c)
        if v[k]<0 or v[l]<0 or (g[i]==g[j] and g[k]==g[l]): add((i,j))
        else: off[i,j]=(k,l)
    while q:
        i,j=q.popleft()
        if (i,j) in off: add(off[i,j])
        if g[i]==g[j]:
            for k in range(4*m):
                if v[k]<0 or k==i or k==j:continue
                if pair(i,k) in seen:add(pair(j,k))
                if pair(j,k) in seen:add(pair(i,k))
        else:
            for a,b in [(i,j),(j,i)]:
                if a in mate and pair(a,mate[a]) in seen:add(pair(mate[a],b))
    resolved=sum((i,j) in seen for i,j in mate.items() if i<j)
    orth={pair(g[i],g[j]) for i,j in seen if g[i]!=g[j]}
    n=v.count(0)+len(cnt)
    a,b=len(cnt)-resolved,n*(n-1)//2-len(orth)
    return dict(valid=a==b==0,score=n,unresolved=a,uncertified=b)
