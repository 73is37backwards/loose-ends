"""Reconstruct the P-only catalogue by a local structural rule; no known z_RL bound."""
from itertools import combinations as choose, permutations
from collections import defaultdict, Counter
from pathlib import Path
from checker import check, skeleton, set_pairs
P=skeleton((0,0,0,0))
F=[{a for a,t in enumerate(row) if t==-1} for row in P]
edges=[(i,j) for i in range(6) for j in range(6) if i!=j and len(F[i]&F[j])==1]

def patterns(E):
    used=set();leaves=defaultdict(list);Q=[]
    for i,j in E:
        if i in used or i in leaves or j in used:return
        if j in leaves and (len(leaves[j])>=2 or F[i]&F[leaves[j][0]]):return
        used.add(i);leaves[j].append(i)
        a,=F[i]-F[j];b,=F[i]&F[j]
        Q.append(tuple(sorted((4*i+a,4*j+b))))
    stars=sum(len(A)==2 for A in leaves.values())
    for loop in [None]+sorted(set(range(6))-(used|set(leaves))):
        if loop is not None and (stars or any(F[loop]==F[i]^F[j] for i,j in E)):continue
        L=[] if loop is None else [tuple(4*loop+a for a in sorted(F[loop]))]
        yield tuple(sorted(Q+L)),(int(bool(L)),len(E)-2*stars,stars)

def trap(R,pairs):
    """Check listed rectangles are ungrounded even with the two-edge identities known."""
    M=set_pairs(P,pairs)
    mate={x:y for p in pairs for x,y in (p,p[::-1])}
    D=set()
    for i,j,a,b in R:
        assert i!=j and a!=b
        for x,y in [(4*i+a,4*j+b),(4*i+b,4*j+a)]:
            assert M[x//4][x%4]>=0 and M[y//4][y%4]>=0 and mate.get(x)!=y
            D.add((x,y));D.add((y,x))
    assert all(x not in mate or (mate[x],y) in D for x,y in D)
    assert not check(M)
def audit_traps(a,b,c,d):
    row=lambda x,y:F.index({x,y})
    U,V,W,H,J=row(a,b),row(b,c),row(c,d),row(a,c),row(a,d)
    e=(4*U+a,4*V+b)
    trap([(V,H,b,d),(U,H,a,d),(U,H,c,d)],[e,(4*H+a,4*H+c)])
    trap([(V,H,b,d),(U,V,c,d),(U,H,a,d)],[e,(4*H+a,4*V+c)])
    trap([(W,J,a,b),(W,J,b,d),(V,J,b,c),(U,J,a,c),(U,J,c,d)],
         [e,(4*W+d,4*V+c),(4*J+a,4*J+d)])
    direct=[e,(4*V+c,4*row(b,d)+b)]
    reverse=[e,(4*V+c,4*U+b)]
    doubleout=[e,(4*U+b,4*row(a,d)+a)]
    for p in [direct,reverse,doubleout]:assert check(set_pairs(P,p),details=True)['unmerged']>0

if __name__=='__main__':
    found=set();groups=Counter()
    for k in range(5):
       for E in choose(edges,k):
          for Q,typ in patterns(E):
             assert Q not in found;found.add(Q);groups[typ]+=1
    print('Structural count by (#loops, #single arcs, #two-leaf stars):')
    for f,n in sorted(groups.items()):print(f,n)
    assert all(check(set_pairs(P,Q)) for Q in found)
    here = Path(__file__).resolve().parent
    file = here.parent / "data" / "ppcodes.txt"
    if not file.is_file():
        file = here / "ppcodes.txt"  # Flat layout used by replay.py.
    actual=set()
    for line in file.read_text().splitlines():
        p,*entry=map(int,line.split());assert len(entry)==2*p
        actual.add(tuple(zip(entry[0::2],entry[1::2])))
    assert found==actual and len(found)==473
    for x in permutations(range(4)):audit_traps(*x)
    print('Identical 473 patterns. Three closed traps and three dependency obstructions checked in all 24 orientations.')
