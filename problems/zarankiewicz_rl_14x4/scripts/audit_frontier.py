"""Audit holes and genuine activation: all connected 3-row states with a P row."""
from pathlib import Path
from itertools import permutations, combinations, combinations_with_replacement
from collections import Counter
import os,json,subprocess,tempfile
from checker import check, free, set_pairs
from graph import components
from stress import pairing,ground,other,line
ROOT=Path(__file__).resolve().parent
os.chdir(ROOT)
def canon(X):
    def ranks(seq):
        id={};out=[]
        for t in seq:
            if t<=0:out.append(t)
            else:
                if t not in id:id[t]=len(id)+1
                out.append(id[t])
        return tuple(out)
    return min(ranks(X[i][j] for i in rows for j in cols)
               for rows in permutations(range(3)) for cols in permutations(range(4)))
def partial(v):
    if not v:yield ();return
    for z in partial(v[1:]):yield z
    for i in range(1,len(v)):
        for t in partial(v[1:i]+v[i+1:]):yield ((v[0],v[i]),)+t
def activate(M):
    E=pairing(M)
    A={e for e in E if line(*e) or other(*e) in E}
    while A!=E:
       added=(E-A)&ground(range(3),A)
       if not added:return False
       A|=added
    return True
def direct():
    P=list(combinations(range(4),2));out=set();tested=0;good=0
    for p in (1,2,3):
        for chosen in combinations(P,p):
            for sdots in combinations_with_replacement(range(4),3-p):
                R=list(chosen)+[(c,) for c in sdots]
                board=lambda roles:[[0 if i in row else -1 for i in range(4)] for row in roles]
                X=board(R);ghost=board([q for q in P if q not in chosen])
                for e in partial(free(X)):
                    if 2*len(e)==len(free(X)):continue
                    tested+=1
                    if len(components([(x//4,y//4) for x,y in e],range(3)))>1:continue
                    Z=set_pairs(X,e)
                    if not activate(Z) or not check(Z+ghost):continue
                    good+=1;out.add(canon(Z))
    print('Direct partials with open ports',tested,'eligible',good,'orbits',len(out),flush=True)
    return out
def generated(w):
    src=Path(w+'.cpp').read_text()
    if w=='referee':
       hook='F[n][g][mask].push_back(u);'
       assert src.count(hook)==1
       src=src.replace(hook,hook+'if(n==3&&mask)u.display(n);')
       args=['3','18']
    else:
       hook='db.a.push_back(move(R.st));'
       assert src.count(hook)==1
       src=src.replace(hook,'''
          if(n==3)for(B ports:R.st.holes)if(ports>>56){
             cout<<"[";for(int r=0;r<n;r++){
                cout<<(r?",[":"[");for(int a=0;a<4;a++){
                   int x=4*r+a;
                   cout<<(a?",":"")<<(z.a[x]?min(x+1,int(z.a[x])):((ports>>x)&1)?-1:0);
                }cout<<"]";
             }cout<<"]"<<endl;
          }
       '''+hook)
       args=['18','3','50000000']
    with tempfile.TemporaryDirectory(dir=ROOT) as d:
      p=Path(d)/'state.cpp';q=Path(d)/'state';p.write_text(src)
      subprocess.run([os.environ.get('CXX','g++'),'-O2','-std=c++20',str(p),'-o',str(q)],check=True)
      rr=subprocess.run([str(q),*args],capture_output=True,check=True,text=True)
    out={canon(json.loads(line)) for line in rr.stdout.splitlines()}
    print(w,'orbits',len(out),flush=True)
    return out
if __name__=='__main__':
    expected=direct()
    for w in ('grammar4','referee'):
       got=generated(w)
       if got!=expected:raise AssertionError((w,len(expected-got),len(got-expected),list(expected-got)[:3],list(got-expected)[:3]))
    print('Exact agreement on the open-port orbit sets, including pending holes.')
