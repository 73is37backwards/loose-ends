from prefix import generate,P0,V0
from checker import *
from itertools import permutations
def prep():
 data=[q for l in generate().values() for q in l]
 with open('ppcodes.txt','w') as f:
    for q in data:print(len(q),*(x for e in q for x in e),file=f)
 return data
def make(data):
 ps=[[] for _ in range(64)]
 for q in data:
    m=0
    for p in q:
      for x in p:m|=1<<(x//4)
    for sq in range(64):
       if m&~sq:continue
       v=[x for x in V0 if (sq>> (x//4))&1 and x not in sum(q,())]
       if len(v)<=4:ps[sq].append((q,v))
 return ps
def tails(data):
 for sq,A in enumerate(make(data)):
    for h in (1,2):
      if h==1: options=[(d,[24+a for a in range(4) if a!=d]+[28]) for d in range(4)]
      else:options=[(-1,[28,29])]
      for q,v in A:
        for d,Q in options:
          for W in permutations(Q,len(v)):
            for rem in perfect([x for x in Q if x not in W]):
              P=list(q)+list(zip(v,W))+rem
              if h==1:
                 S=P0+[[-1 if x!=d else 0 for x in range(4)]]
                 M=set_pairs(S,[(x,y) for x,y in P if max(x,y)<28])
                 if not check(M):continue
              yield sq,h,d,P
if __name__=='__main__':
 c=Counter();data=prep()
 with open('tails.txt','w') as f:
   for sq,h,d,P in tails(data):
       c[sq,h]+=1
       print(sq,h,d,len(P),*(x for e in P for x in e),file=f)
 print('counts:',sum(c.values()),len(c))
 for k in range(7):
    for h in [1,2]:
      v=[c[sq,h] for sq in range(64) if sq.bit_count()==k]
      print(k,h,min(v),max(v),sum(v)/len(v))
