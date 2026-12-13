"""Small end-to-end positive and negative controls for BOTH component generators.
The full-sized source files are never modified. Build local diagnostic variants on a copy.
"""
import json, tempfile, subprocess, itertools, os
from collections import Counter
from pathlib import Path
from checker import perfect, free, check, set_pairs
from graph import pairs,components
from itertools import permutations, product, combinations

base=Path(__file__).resolve().parent
os.chdir(base)
def norm(X):
    def relabel(Y):
        a={};out=[]
        for t in Y:
            if t==0:out.append(0)
            else:
                if t not in a:a[t]=len(a)+1
                out.append(a[t])
        return tuple(out)
    return min(relabel(X[i][j] for i in rows for j in cols)
               for rows in permutations(range(len(X))) for cols in permutations(range(4)))
def direct(n):
    cnt=Counter();tried=0
    # S4 is transitive on a single unordered pair. Two distinct pairs are
    # either adjacent or disjoint, and S4 is transitive within either type.
    roles=[[(0,1)]] if n==3 else [[(0,1),(0,2)],[(0,1),(2,3)]]
    for P in roles:
      ghosts=[[0 if c in ab else -1 for c in range(4)] for ab in combinations(range(4),2) if ab not in P]
      for a,b in product(range(4),repeat=2):
        X=[[0 if c in ab else -1 for c in range(4)] for ab in P+[(a,),(b,)]]
        for Q in perfect(free(X)):
          tried+=1
          if len(components([(x//4,y//4) for x,y in Q],range(n)))!=1:continue
          M=set_pairs(X,Q)
          if check(M+ghosts):cnt[norm(M)]+=1
    print('Direct',n,'tried',tried,'passed',sum(cnt.values()),'orbits',len(cnt),flush=True)
    return set(cnt)
def instrumentation(which):
    src=Path(which+'.cpp').read_text()
    if which=='referee':
        # Include the 3-row boundary case (s=2, p=1) which is NOT overweight.
        assert src.count('n<3*g-2')==3
        src=src.replace('n<3*g-2','n<3*g-3')
        args=['4','18']
    else:
        # R.full requires extendability to all six prescribed P positions,
        # not just local closure of the occupied rows (the diagnostic dosat).
        assert src.count('finalgraphs[n][g].push_back(z);')==1
        src=src.replace('finalgraphs[n][g].push_back(z);','finalgraphs[n][g].push_back(z);if(g==2 && R.full)z.print(cout);')
        args=['18','4','50000000']
    with tempfile.TemporaryDirectory(dir=base) as tmp:
       p=Path(tmp)/'audit.cpp';p.write_text(src)
       out=Path(tmp)/'audit'
       subprocess.run([os.environ.get('CXX','g++'),'-O2','-std=c++20',str(p),'-o',str(out)],check=True)
       r=subprocess.run([str(out),*args],check=True,capture_output=True,text=True)
    items=[json.loads(line) for line in r.stdout.splitlines()]
    result={}
    for n in [3,4]:
       A={norm(x) for x in items if len(x)==n}
       print(which,n,'orbits',len(A),flush=True)
       result[n]=A
    return result
if __name__=='__main__':
    expected={n:direct(n) for n in (3,4)}
    assert expected[3] and not expected[4]
    for w in ['grammar4','referee']:
       got=instrumentation(w)
       if got!=expected:raise AssertionError(str({n:(expected[n]-got[n],got[n]-expected[n]) for n in (3,4)}))
    print('Exact agreement on the orbit SETS, not merely their cardinalities.')
