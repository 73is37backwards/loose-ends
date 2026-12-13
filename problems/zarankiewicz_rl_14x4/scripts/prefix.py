from graph import *
from itertools import permutations
P0=skeleton((0,0,0,0))
V0=free(P0)
def generate():
 candidates=[p for p in choose(V0,2) if check(set_pairs(P0,[p]))]
 D=defaultdict(list)
 for k in range(5):
    for q in choose(candidates,k):
        if len(set(sum(q,())))!=2*k:continue
        X=set_pairs(P0,q)
        if not check(X):continue
        D[canonical(q)].append(q)
 return D
def transform(f):
 rowlist=list(choose(range(4),2))
 lookup={i:rowlist.index(tuple(sorted(f[a] for a in v))) for i,v in enumerate(rowlist)}
 return [4*lookup[i//4]+f[i%4] for i in range(24)]
tfs=[transform(x) for x in permutations(range(4))]
def canonical(q):
 return min(tuple(sorted(tuple(sorted((f[a],f[b]))) for a,b in q)) for f in tfs)
if __name__=='__main__':
 D=generate()
 with open('prefixes.txt','w') as f:
    for i,(p,L) in enumerate(D.items()):
      print(i,len(L),p)
      print(len(p),*(x for q in p for x in q),file=f)
