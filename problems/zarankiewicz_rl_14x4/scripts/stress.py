"""Counterexample-first controls for the active-component decomposition.
Use: python stress.py [--full-core]
"""
from collections import defaultdict,deque,Counter
from itertools import combinations as choose, permutations
from random import Random
from pathlib import Path
import json,sys
from checker import check,seed16,seed15,rect_table,skeleton,set_pairs,free
from graph import components

def couple(x,y):
    return (x,y) if x<y else (y,x)
def line(x,y):
    return x//4==y//4 or x%4==y%4
def other(x,y):
    return couple(4*(x//4)+y%4,4*(y//4)+x%4)
def pairing(X):
    labels=defaultdict(list)
    for r,row in enumerate(X):
        for c,h in enumerate(row):
            if h>0:labels[h].append(4*r+c)
    return {tuple(ab) for ab in labels.values()}
def ground(rows,A):
    cells=[4*i+j for i in rows for j in range(4)]
    mate={x:y for e in A for x,y in (e,e[::-1])}
    G={e for e in choose(sorted(cells),2) if line(*e)}
    G|=A
    queue=deque(G)
    def push(e):
        if e not in G:G.add(e);queue.append(e)
    while queue:
        x,y=queue.popleft()
        if not line(x,y):push(other(x,y))
        if (x,y) not in A:
            if x in mate:push(couple(mate[x],y))
            if y in mate:push(couple(mate[y],x))
    return G
def trace(X,rng,positive):
    """Check all activations are local, with holes equal to unassigned ports."""
    n=len(X);M=pairing(X);A=set();stats=Counter()
    while A!=M:
        K=ground(range(n),A)
        choices=[]
        for e in sorted(M-A):
            if e in K:choices.append((e,))
            if not line(*e) and e<other(*e) and other(*e) in M-A:choices.append((e,other(*e)))
        assert choices
        group=rng.choice(choices)
        cc=components([(x//4,y//4) for x,y in A],range(n))
        rows=sorted({i for c in cc.values() if any(x//4 in c for e in group for x in e) for i in c})
        core={e for e in A if e[0]//4 in rows}
        if len(group)==1:assert group[0] in ground(rows,core)
        else:assert other(*group[0])==group[1]
        A.update(group);core.update(group)
        occ=set(x for a in core for x in a)
        s=sum(X[i].count(0)==1 for i in rows)
        f=sum(X[i][j]>0 and 4*i+j not in occ for i in rows for j in range(4))
        g=len(core)-len(rows)+1
        assert f==s-2*g+2
        if positive:
            projected=[[0 if x==0 else x if 4*i+j in occ else -1 for j,x in enumerate(row)]
                       for i,row in enumerate(X) if i in rows or row.count(0)==2]
            assert check(projected)
        stats[len(group),g]+=1
    K=ground(range(n),A)
    status=check(X,details=True)
    assert status['unmerged']==0 and status['valid']==positive
    assert (len(K)==n*4*(n*4-1)//2)==positive
    return stats
def core_audit():
    S=skeleton((0,0,0,0))
    def allpartial(v):
        if not v:yield ();return
        yield from allpartial(v[1:])
        for i in range(1,len(v)):
            for rem in allpartial(v[1:i]+v[i+1:]):yield ((v[0],v[i]),)+rem
    counts=[0]*7;total=0
    for Q in allpartial(free(S)):
        total+=1
        if not check(set_pairs(S,Q)):continue
        counts[len(Q)]+=1
        cc=components([(a//4,b//4) for a,b in Q],range(6))
        assert sum(a//4==b//4 for a,b in Q)<=1
        for C in cc.values():
            assert len(C)<=3
            if len(C)>=2:assert sum(a//4 in C for a,b in Q)==len(C)-1
    assert total==140152 and counts==[1,30,204,232,6,0,0]
    print('P-only partial matchings:',total,counts,flush=True)
def main():
    two=[[1,0,-1,-1],[1,0,-1,-1]]
    three=two+[[0,0,-1,-1]]
    assert check(two,False) and not check(three,False)
    print('Vertical P-P counterexample test: two rows pass; adding the isolated P row obstructs.',flush=True)
    for bad in ([],[[0,0,0]],[[1,0,0,0]],[[1,1,1,0]],[[0,0,0,0],[0,0,0,0]],[[-2,0,0,0]],[[False,0,0,0]]):
        try:check(bad,False)
        except ValueError:pass
        else:raise AssertionError(bad)
    assert check([[0,0,0,0]],False)
    assert check([[-1,-1,-1,-1]],False)
    assert check([[1,2,-1,-1],[2,1,-1,-1]],False)
    assert not check([[1,0,-1,-1],[0,1,-1,-1]],False)
    print('Malformed records rejected; empty support, one row, complementary pairs and circular diagonals tested.',flush=True)
    rng=Random(835)
    here = Path(__file__).resolve().parent
    data = here.parent / "data"
    if not (data / "lower37.json").is_file():
        data = here  # The replay driver stages code and data together.
    W = json.loads((data / "lower37.json").read_text())
    F = json.loads((data / "false38.json").read_text())
    print('Negative 38 control:',check(F,details=True),flush=True)
    for XX in [W,seed15,seed16,F]:
        for _ in range(40):
            cells=list(range(4));rng.shuffle(cells)
            Y=[[row[j] for j in cells] for row in XX]
            rng.shuffle(Y)
            assert check(Y)==(XX!=F)
    print('160 random relabellings passed.',flush=True)
    for name,X,pos in [('seed16',seed16,True),('false38',F,False)]:
        cnt=Counter()
        for _ in range(25):cnt.update(trace(X,rng,pos))
        print('Activation traces',name,25,'steps',sum(cnt.values()),'simultaneous',sum(t for (w,_),t in cnt.items() if w==2),flush=True)
    if '--full-core' in sys.argv:core_audit()
if __name__=='__main__':main()
