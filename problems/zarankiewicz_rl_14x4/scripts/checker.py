"""Checker: iterative deletion of grounded rectangles, independent of edge worklist.

Run as a program, it writes lower37.json to the current directory; replay.py runs it in a
temporary directory and compares that file with data/lower37.json.
"""
from collections import defaultdict, Counter
from itertools import combinations as choose, combinations_with_replacement
from functools import lru_cache

@lru_cache(maxsize=None)
def rect_table(m):
    idx={}; rects=[]
    for i,j in choose(range(m),2):
        for a,b in choose(range(4),2):
            x,y,z,t=4*i+a,4*j+b,4*i+b,4*j+a
            v=len(rects)
            idx[x,y]=idx[y,x]=idx[z,t]=idx[t,z]=v
            rects.append((x,y,z,t))
    return rects,idx

def check(mat, require_limited=True, details=False, with_trace=False):
    """0=one-edge, -1=hole, any positive integer=two-edge ID occurring twice."""
    m=len(mat)
    if not m or any(len(row)!=4 for row in mat): raise ValueError('bad shape')
    vals=sum((list(row) for row in mat),[])
    if any(type(x) is not int or x< -1 for x in vals): raise ValueError('bad values')
    occ=defaultdict(list)
    for i,x in enumerate(vals):
        if x>0: occ[x].append(i)
    if any(len(v)!=2 for v in occ.values()): raise ValueError('ID multiplicity')
    mates={i:j for a,b in occ.values() for i,j in ((a,b),(b,a))}
    rs,ix=rect_table(m)
    ns=vals.count(0)
    if require_limited and m>=6 and ns!=m+6: raise ValueError('not limited')
    if require_limited and m<6: raise ValueError('limited check implemented only for m>=6')
    if any(all(vals[x]==0 for x in r) for r in rs): raise ValueError('singleton C4')
    U={j for j,(a,b,c,d) in enumerate(rs)
           if min(vals[a],vals[b],vals[c],vals[d])>=0
           and not(mates.get(a)==b and mates.get(c)==d)}
    log=[]
    while True:
        old=len(U)
        for j in sorted(U):
            a,b,c,d=rs[j]
            for x,y in ((a,b),(b,a),(c,d),(d,c)):
                if x not in mates: continue
                z=mates[x]
                if ix.get((x,z)) not in U and ix.get((z,y)) not in U:
                    U.remove(j)
                    if with_trace:log.append([j,x,z,y])
                    break
        if len(U)==old: break
    if not (details or with_trace): return not U
    return dict(valid=not U,rows=m,ones=ns,pairs=len(mates)//2,holes=vals.count(-1),
                N=ns+len(mates)//2,unknown=len(U),unmerged=sum(ix.get(tuple(r)) in U for r in occ.values()),
                unresolved_ids=[k for k,r in occ.items() if ix.get(tuple(r)) in U],trace=log)

def skeleton(dist):
    return [[0 if c in S else -1 for c in range(4)] for S in
            list(choose(range(4),2))+[(j,) for j,t in enumerate(dist) for _ in range(t)]]

def free(mat):
    return [4*i+j for i,r in enumerate(mat) for j,x in enumerate(r) if x==-1]

def set_pairs(mat,pairs):
    a=[list(r) for r in mat]
    for lab,pair in enumerate(pairs,1):
        for i in pair:
            assert a[i//4][i%4]==-1
            a[i//4][i%4]=lab
    return a

def perfect(v):
    if len(v)==0:
        yield []
    for i in range(1,len(v)):
        for t in perfect(v[1:i]+v[i+1:]):
            yield [(v[0],v[i])]+t

def types(s):
    return [q for q in combinations_with_replacement(range(s+1),4) if sum(q)==s]
seed16=[[0,0,1,1],[0,2,0,3],[0,4,5,0],[6,0,0,7],[8,0,9,0],[10,6,0,0],
 [11,12,0,13],[13,7,0,11],[14,15,16,0],[16,17,14,0],[15,18,10,0],[19,19,17,0],
 [12,3,8,0],[20,21,21,0],[18,5,20,0],[2,9,4,0]]
seed15=[[0,0,1,2],[0,3,0,4],[0,5,5,0],[6,0,0,7],[8,0,2,0],[3,9,0,0],
 [7,10,8,0],[-1,11,0,12],[13,0,14,15],[16,10,0,16],[11,6,0,9],[1,0,13,12],
 [4,0,15,14],[17,17,0,18],[18,19,0,19]]
def deletions(mat,rows):
    gone={x for i in rows for x in mat[i] if x>0}
    return [[-1 if x in gone else x for x in r] for i,r in enumerate(mat) if i not in rows]

if __name__=='__main__':
    for x in ([[1,1,-1,-1]],[[1,2,-1,-1],[2,1,-1,-1]],[[0,-1,-1,-1],[-1,0,-1,-1]]):
        assert check(x,False)
    assert not check([[1,0,-1,-1],[0,1,-1,-1]],False)
    assert check(seed16) and check(seed15)
    for x in seed15,seed16: print(check(x,details=True))
    for i in range(6,15):
        M=deletions(seed15,[i])
        if len(free(M))==2:
            print('14x4 from 15 minus row',i+1,check(M,details=True))
            assert check(M)
            import json
            open('lower37.json','w').write(json.dumps(M)+'\n')
            break
    S=skeleton((0,0,0,0))
    counts=Counter()
    for P in perfect(free(S)):
        v=check(set_pairs(S,P),details=True)
        counts[v['valid'],v['unmerged']]+=1
    print('6x4:',sum(counts.values()), sorted(counts.items()))
    assert sum(counts.values())==10395 and not any(k[0] for k in counts)
    print('14x4:',len(types(8)),types(8))
