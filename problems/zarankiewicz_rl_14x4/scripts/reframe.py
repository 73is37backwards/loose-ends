"""Finite Boolean certificates vs exact walks on rectangle-residual graphs.
Exhaust all assignments (dots / holes / pairs) on a 2 by 4 board.
Run: python reframe.py
"""
from itertools import combinations
from checker import check, rect_table

def data(M):
    n=len(M);cells=sum(M,[]);occ=[x for x,u in enumerate(cells) if u>=0]
    pairs=[(x,y) for x,y in combinations(occ,2) if cells[x]>0 and cells[x]==cells[y]]
    rects,idx=rect_table(n)
    def ix(a,b):return idx.get((a,b),-1)+1
    ground={0}
    for i,(a,b,c,d) in enumerate(rects,1):
       if min(cells[h] for h in (a,b,c,d))==-1 or ((a,b) in pairs and (c,d) in pairs):
          ground.add(i)
    rules=[(ix(x,y),[(ix(x,z),ix(y,z)) for z in occ if z not in (x,y)]) for x,y in pairs]
    return len(rects)+1, ground, rules

def boolean(F):
    size,root,rules=F
    zeros=sum(1<<i for i in root)
    for X in range(2,1<<size,2):
        if X&zeros:continue
        if all(((X>>e)&1) or all(not (((X>>i)^(X>>j))&1) for i,j in arcs) for e,arcs in rules):
            return False
    return True

def walk(F,premature=False):
    """Integer numerator of the absorption probability; no floating point."""
    size,root,rules=F
    A=set(range(len(rules))) if premature else set()
    for _ in range(len(rules)+1):
        nbr=[set() for _ in range(size)]
        def edge(u,v):
            if u!=v:nbr[u].add(v);nbr[v].add(u)
        for v in root:edge(0,v)
        for j in A:
            e,arcs=rules[j];edge(0,e)
            for x,y in arcs:edge(x,y)
        D=1+max(map(len,nbr))
        num=[1]+[0]*(size-1)
        for _ in range(size-1):
            num=[num[0]*D]+[(D-len(nbr[i]))*num[i]+sum(num[v] for v in nbr[i]) for i in range(1,size)]
        add={j for j,(e,_) in enumerate(rules) if num[e]}
        if add<=A:return all(num)
        A|=add
    raise AssertionError('activation loop exceeded number of selected pairs')

def all_displays(vectors,free,label=1):
    if not free:
        yield [vectors[:4],vectors[4:]];return
    x=free[0]
    for dot in [-1,0]:
        vectors[x]=dot
        yield from all_displays(vectors,free[1:],label)
    vectors[x]=label
    for i in range(1,len(free)):
        vectors[free[i]]=label
        yield from all_displays(vectors,free[1:i]+free[i+1:],label+1)
if __name__=='__main__':
    total=valid=c4=cheat=0;bad=None
    for M in all_displays([0]*8,list(range(8))):
       total+=1
       try:y=check(M,False)
       except ValueError as ex:
           if str(ex)!='singleton C4':raise
           c4+=1;continue
       F=data(M)
       assert y==boolean(F)==walk(F),(M,y,boolean(F),walk(F))
       valid+=y
       if not y and walk(F,True):cheat+=1
    M=[[1,0,-1,-1],[0,1,-1,-1]]
    assert not boolean(data(M)) and walk(data(M),True)
    print('All disjoint displays on 2x4:',total,'C4 rejected:',c4,'compared:',total-c4)
    print('Valid:',valid,'invalid after C4:',total-c4-valid,'premature-identity false positives:',cheat)
