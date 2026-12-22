from itertools import combinations_with_replacement
from collections import Counter

def numeric(gaps):
    F=max(gaps,default=0)
    return 0 not in gaps and all(
      any(x in gaps or z-x in gaps for _ in [None])
      for z in gaps for x in range(1,z))
def children(G):
    F=max(G,default=0)
    m=next(x for x in range(1,F+2) if x not in G)
    return [G|{z} for z in range(F+1,F+m+1) if all(x in G or z-x in G for x in range(1,z))]

def criterion(G,k):
    g=len(G); D=g-k+1
    A=set(sorted(G,reverse=True)[:k-1])
    P=sorted(set(range(1,D+1))-G)
    Q=sorted((G-A)-set(range(1,D+1)),reverse=True)
    assert len(P)==len(Q)
    return (not any(x+y in A for x,y in combinations_with_replacement(Q,2))
         and all(a-q<=p or a-q in G for p,q in zip(P,Q) for a in A if a>q))
def direct(G,k):
    g=len(G); D=g-k+1
    cur=set(G)
    while True:
        m=next(x for x in range(1,D+2) if x not in cur)
        if m>D: return True
        q=sorted(cur,reverse=True)[k-1]
        assert q>D
        cur.remove(q);cur.add(m)
        if not numeric(cur):return False

L=[set()];tests=0;good=0
for g in range(0,15):
    A=Counter()
    for G in L:
        assert numeric(G)
        for k in range(2,g+1):
            D=g-k+1
            q=sorted(G,reverse=True)[k-1]
            m=next(x for x in range(1,g+2) if x not in G)
            if 2*q in set(sorted(G,reverse=True)[:k-1]):
                A[k]+=1
            if m>D:continue
            c=criterion(G,k);d=direct(G,k)
            assert c==d,(G,k,c,d)
            tests+=1;good+=c
    print(g,len(L),dict(A))
    L=[C for G in L for C in children(G)]
print('Total tested',tests,'successful',good)
