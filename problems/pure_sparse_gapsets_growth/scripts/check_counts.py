from math import comb,sqrt
from collections import Counter

def choose(n,k):return comb(n,k) if 0<=k<=n else 0

def stable(W):
    out=[[0,0,0] for _ in range(W+1)]
    for u in [-1,*range(1,2*W)]:
        masks=range(1<<(u-1),1<<u) if u>0 else [0]
        for L in masks:
            l=L.bit_count()
            if l>W+1:continue
            E=[c for c in range(1,u+1) if L>>(c-1)&1 and all((L>>(i-1)&1) or (L>>(c-i-1)&1) for i in range(1,c//2+1))]
            # negative onset: min H=-t, H has at least one, C any subset E
            for t in range(1,W-u+2):
                for h in range(1,t+1):
                    for c in range(len(E)+1):
                        w=l+h+c-1+u+t
                        if w<=W:out[w][0]+=choose(t-1,h-1)*choose(len(E),c)
            # positive onset: choose v=min C and remaining C from larger eligible elements
            for j,v in enumerate(E):
                for c in range(1,len(E)-j+1):
                    w=l+c-1+u-v
                    if w<=W:out[w][1 if c==1 else 2]+=choose(len(E)-j-1,c-1)
    return out

def tree(G):
    F=max(G,default=0);m=next(i for i in range(1,F+2) if i not in G)
    for v in range(F+1,F+m+1):
        if all(x in G or v-x in G for x in range(1,v//2+1)):
            yield G|{v}

def true_counts(maxg):
    GS=[set()]; diag={0:1}
    for g in range(1,maxg+1):
        GS=[H for G in GS for H in tree(G)]
        if g%3==0:
            w=g//3; diag[w]=sum(max(b-a for a,b in zip(sorted(G),sorted(G)[1:]))==2*w for G in GS)
    return diag

if __name__=='__main__':
    import sys
    W=int(sys.argv[1]) if len(sys.argv)>1 else 9
    out=stable(W)
    known=[1,2,5,12,30,70,167,395,936,2212]
    for w,t in enumerate(out):
        print(w,*t,sum(t),round(sum(t)/(1+sqrt(2))**w,7))
        if w<len(known):assert sum(t)==known[w],(w,t,known[w])
    # independent generation by the numerical semigroup tree for genus <=15
    for w,c in true_counts(15).items():assert c==sum(out[w]),(w,c,out[w])
    print('PASS: all OEIS terms and genus-tree 0<=w<=5')
