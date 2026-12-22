#!/usr/bin/env python3
"""Independent finite tests for the r-minimal construction.

The infinite conclusion follows from the proof; these tests exercise local
tag/separation, selected witness representations, and translated collisions.
"""
from collections import Counter, defaultdict
from itertools import combinations_with_replacement


def tags(m,k,L,M,a):
    v=a+m
    R=(4*k+4)*(v+1)+4*m+4*k+3
    G=2*k*(M+L+1)*(a+1)+4*(M+L+1)+2*M+1
    return [(G+1)*R**i for i in range(m)],(G+1)*R**m


def msums(D,k):
    out=defaultdict(list)
    for X in combinations_with_replacement(sorted(D),k):
        out[sum(X)].append(X)
    return out


def instance(h,r):
    k=h-1
    initial=[(4*k+2)**i for i in range(2*r*k)]
    D=set(initial)
    anchor=[tuple(initial[i*k:(i+1)*k]) for i in range(2*r)]
    ss=[sum(g) for g in anchor]
    assert len(set(ss))==2*r
    F=set()
    M=max(r,(4*k+2)**(2*r*k))
    stages=0
    witnesses=[]
    for mode in ("C","mixed","B","mixed"):
        old=sorted(D)
        bcount=(0 if mode=="C" else r if mode=="B" else 1)
        # Different old B elements and distinct allowed old C complements.
        B=old[:bcount]
        C=[d for d in range(2*r+1) if d not in F][:r-bcount]
        chosen={(h*u+1) for u in B}|{h*d for d in C}
        assert len(chosen)==r
        u_bound=len(D)+2*r*k
        L=M+1+stages+(stages+1)**2*(len(F)+u_bound**k+u_bound)
        W,T=tags(r*(k-1),k,L,M,len(C))
        new=[]
        planted=[]
        p=0
        N=k*T
        for d in C:
            xs=tuple(T+x for x in W[p:p+k-1])
            ys=xs+(T-d-sum(W[p:p+k-1]),)
            p+=k-1
            new.extend(ys)
            planted.append((d,tuple(sorted(ys))))
        for u in B:
            xs=tuple(T+x for x in W[p:p+k-1])
            d=T-u-sum(W[p:p+k-1])
            p+=k-1
            new.extend(xs)
            assert d>L and d not in F
            planted.append((d,tuple(sorted(xs+(u,)))))
        assert len(set(new))==len(new) and min(new)>M and max(new)<N
        D.update(new)
        R=msums(D,k)
        keep={d for d,_ in planted}
        assert len(keep)==r
        deletions={N-t for t in R if t<=N}-keep
        assert all(L<d<=N for d in deletions)
        F.update(deletions)
        reps=[(d,X) for t,XX in R.items() if 0<=N-t and N-t not in F
              for d in [N-t] for X in XX]
        assert sorted(reps)==sorted(planted)
        support=[{h*x+1 for x in X}|{h*d} for d,X in reps]
        assert all(len(s)==h and len(s&chosen)==1 for s in support)
        assert all(not x&y for i,x in enumerate(support) for y in support[i+1:])
        witnesses.append((N,tuple(sorted(planted))))
        # Exhaust all nonzero translations admitting at least one match.
        hits=Counter(t-s for t in R for s in ss if t!=s)
        assert max(hits.values(),default=0)<=r
        stages+=1
        M=N
    R=msums(D,k)
    for N,planted in witnesses:
        reps=tuple(sorted((N-t,X) for t,XX in R.items() if 0<=N-t and N-t not in F for X in XX))
        assert reps==planted
    return stages,len(D),len(F),len(R)


def negative_controls():
    # Removing anchor disjointness can violate the r=2 collision bound:
    # three anchors sharing 1 translate by +10 after replacing 1 by 11.
    sums={1+2,1+3,1+4}
    t={11+2,11+3,11+4}
    assert sum(s+10 in t for s in sums)>2
    # Dropping tag uniqueness would create an unintended old-complement
    # representation: two C groups with offsets (+W,-W-d) collide.
    W=17
    T=100
    d=3
    # Different tag assignments with duplicate weight give noninjective labels.
    labels=[T+W,T-W-d,T+W,T-W-d]
    assert len(set(labels))<len(labels)


if __name__=="__main__":
    for h,r in ((3,2),(3,3),(4,2),(4,3),(5,2)):
        print(h,r,instance(h,r))
    negative_controls()
    print("diagnostics passed")

