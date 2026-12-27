#!/usr/bin/env python3
"""Independent exact regression audit of the graph/Johnson metric bridge.

Enumerates every ordered pair in O_(m+1), 0<=m<=6. Actual walks are
computed by BFS on the disjointness graph crossed with parity, not by
using the formula under test. A graph edge may be a loop in the degenerate
m=0 case because Lean's disjointness adjacency permits the sole empty set
to be disjoint from itself. The shortest-distance and unique-ball claims
are unchanged by that convention.
"""
from collections import deque
from itertools import combinations
from math import comb


def require(c, message):
    if not c:
        raise ValueError(message)


def graph(m):
    n = 2*m+1
    full = (1 << n)-1
    vertices = [sum(1 << x for x in A) for A in combinations(range(n),m)]
    index = {x:i for i,x in enumerate(vertices)}
    adj = []
    for x in vertices:
        # All m-subsets of the complement (size m+1) are obtained by
        # deleting one complement element; this is literal disjointness.
        comp = full ^ x
        row = []
        rem = comp
        while rem:
            bit = rem & -rem
            row.append(index[comp ^ bit])
            rem ^= bit
        require(len(row)==m+1, f"wrong degree at m={m}, x={x}")
        adj.append(row)
    return vertices,index,adj


def parity_distances(adj,source):
    n = len(adj)
    ds = [-1]*(2*n)
    start = 2*source
    ds[start] = 0
    queue = deque([start])
    while queue:
        state = queue.popleft()
        vertex,parity = divmod(state,2)
        nxtparity = parity ^ 1
        depth = ds[state]+1
        for y in adj[vertex]:
            nxt = 2*y+nxtparity
            if ds[nxt]==-1:
                ds[nxt]=depth
                queue.append(nxt)
    require(-1 not in ds, "parity graph unexpectedly disconnected")
    return ds


def perfect_count(distances,centres,e):
    return [sum(distances[c][t] <= e for c in centres) for t in range(len(distances[0]))]


def audit(m):
    verts,index,adj=graph(m)
    n=len(verts)
    k=m+1
    require(n==comb(2*m+1,m), "wrong vertex cardinality")
    fresh=1 << (2*m+1)
    full=(1 << (2*m+2))-1
    plus=[x|fresh for x in verts]
    minus=[full^x for x in plus]
    all_dist=[]
    even_checks=odd_checks=0
    diameter=0
    for xi,x in enumerate(verts):
        ds=parity_distances(adj,xi)
        row=[]
        for yi,y in enumerate(verts):
            t=(x&y).bit_count()
            i=(x&~y).bit_count()
            j=t+1
            even,odd=ds[2*yi:2*yi+2]
            # Exact shortest even/odd graph walk formulas, independent BFS.
            require(even==2*i and odd==2*t+1,(m,x,y,even,odd,i,t))
            d=min(even,odd)
            row.append(d)
            diameter=max(diameter,d)
            # Exact antipodal Johnson distances in both orientations.
            require((plus[xi]&~plus[yi]).bit_count()==i,(m,x,y,"++"))
            require((minus[xi]&~minus[yi]).bit_count()==i,(m,x,y,"--"))
            require((plus[xi]&~minus[yi]).bit_count()==j,(m,x,y,"+-"))
            require((minus[xi]&~plus[yi]).bit_count()==j,(m,x,y,"-+"))
            # All relevant even and odd radii, including beyond diameter.
            for r in range(m+2):
                require((d<=2*r)==(i<=r or j<=r),(m,x,y,r,"even radius"))
                even_checks+=1
            for R in range(1,m+3):
                require((d<=2*R-1)==(i<R or t<R),(m,x,y,R,"odd radius"))
                require((d<=2*R-1)==(i<R or j<=R),(m,x,y,R,"odd paired"))
                # Exact lower cap membership for original m-set x.
                require((d<=2*R-1)==((x&plus[yi]).bit_count()>=k-R or
                                      (x&minus[yi]).bit_count()>=k-R),
                        (m,x,y,R,"odd cap"))
                odd_checks+=1
        all_dist.append(row)
    require(diameter==m,(m,diameter,"unexpected odd graph diameter"))
    # Singleton is perfect exactly when its radius covers whole graph.
    for e in range(m+3):
        counts=perfect_count(all_dist,[0],e)
        require(all(c==1 for c in counts)==(e>=m),(m,e,"singleton"))
    # Radius zero is the whole vertex set (excluded from main theorem).
    require(all(c==1 for c in perfect_count(all_dist,list(range(n)),0)),(m,"radius zero"))
    # Every old odd ball size and its balanced lower cap count agree.
    for R in range(1,k//2+1):
        phi=sum(comb(k-1,j)*comb(k+1,j+1) for j in range(R))
        psi=sum(comb(k,j)*comb(k,j+1) for j in range(R))
        require(k*phi==(k+1)*psi,(m,R,"phi/psi"))
        require(all(sum(d<=2*R-1 for d in row)==phi for row in all_dist),(m,R,"ball count"))
        X=plus[0]
        count=sum((X&sum(1<<j for j in T)).bit_count()>=k-R
                  for T in combinations(range(2*k),k-1))
        require(count==psi,(m,R,"balanced cap count"))
    if m==3:
        lines=[sum(1<<((d+i)%7) for d in (0,1,3)) for i in range(7)]
        cc=[index[x] for x in lines]
        require(len(set(cc))==7,"Fano line set")
        require(all(c==1 for c in perfect_count(all_dist,cc,1)),"Fano radius-1 perfect code rejected")
        require(any(c!=1 for c in perfect_count(all_dist,cc,2)),"Fano incorrectly accepted at radius2")
        print("Fano O_4: seven centers, every radius-1 ball uniquely covers its vertices; radius 2 is not perfect.")
        # Lift the Fano lines and their complements: a nontrivial balanced
        # beta(1) design, which must be allowed (the main exclusion is R>=2).
        L={plus[c] for c in cc}|{minus[c] for c in cc}
        require(len(L)==14,"Fano lift cardinality")
        require(all(sum((X&Y).bit_count()>=k-1 for Y in L)==1
                    for X in verts),"Fano lift old caps")
        for T in combinations(range(2*k),k-1):
            X=sum(1<<i for i in T)
            require(sum((X&Y).bit_count()>=k-1 for Y in L)==1,"Fano lift all caps")
        print("Fano lift: 14-center beta(1) design verified on all 56 lower subsets (R=1 is allowed).")
    print(f"m={m}: {n} vertices, {n*n} ordered pairs, {even_checks} even-radius and {odd_checks} odd-radius checks; singleton/whole-space controls pass.")
    return n*n,even_checks,odd_checks


if __name__ == '__main__':
    totals=[0,0,0]
    for m in range(7):
        for j,c in enumerate(audit(m)):
            totals[j]+=c
    print(f"PASS: {totals[0]} ordered pairs, {totals[1]} even-radius, {totals[2]} odd-radius checks. All exact integers.")
