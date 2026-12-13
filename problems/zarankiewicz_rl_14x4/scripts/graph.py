from checker import *
def components(edges,vertices):
 P={x:{x} for x in vertices}
 for x,y in edges:
    v=P[x]|P[y]
    for i in v:P[i]=v
 return {min(s):sorted(s) for s in P.values()}
def pairs(X):
 p=defaultdict(list)
 for r,row in enumerate(X):
    for c,x in enumerate(row):
       if x>0:p[x].append((r,c))
 return list(p.values())
def profile(X):
 M=pairs(X)
 cc=components([(r,s) for (r,a),(s,b) in M],range(len(X)))
 print('rows',cc)
 for C in cc.values():print([len(C),len([p for p in M if p[0][0] in C]),len([r for r in C if r<6])],components([(a,b) for (r,a),(s,b) in M if r in C],range(4)), [(r+1,a+1,s+1,b+1) for (r,a),(s,b) in M if r in C])
 print('cols',components([(a,b) for (r,a),(s,b) in M],range(4)))
if __name__=='__main__':
 import json
 for X in [seed15,seed16]:profile(X)
