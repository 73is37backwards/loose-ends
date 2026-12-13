"""Small standalone checker for one positive 37-edge certificate, Python >=3.9.
Does not import the generating program. 'python verify37.py' verifies the fixed files.
"""
import json
from pathlib import Path
from collections import Counter
from itertools import combinations

def require(test):
    if not test:raise ValueError('bad witness or invalid derivation')

def replay(M,steps):
    require(len(M)==14 and all(len(row)==4 for row in M))
    flat=sum(M,[])
    require(all(type(x) is int and x>=-1 for x in flat))
    require(flat.count(0)==20 and flat.count(-1)==2)
    labels=Counter(x for x in flat if x>0)
    require(len(labels)==17 and set(labels.values())=={2})
    def line(x,y):return x//4==y//4 or x%4==y%4
    def corners(x,y):return (x//4*4+y%4,y//4*4+x%4)
    def selected(x,y):return flat[x]>0 and flat[x]==flat[y] and x!=y
    def mark(x,y):
        if line(x,y):return None
        return tuple(sorted((x,y,*corners(x,y))))
    all_rect={mark(x,y) for x,y in combinations(range(56),2) if not line(x,y)}
    require(len(all_rect)==546)
    left=set()
    for R in all_rect:
        a,b,c,d=R
        require(any(flat[i]!=0 for i in R))
        if -1 not in (flat[i] for i in R) and not(selected(a,d) and selected(b,c)):
            left.add(R)
    for step in steps:
        require(type(step) is list and len(step)==3)
        require(all(type(x) is int and 0<=x<56 for x in step))
        x,z,y=step
        require(len(set(step))==3 and selected(x,z) and flat[y]>=0)
        rectangle=mark(x,y)
        require(rectangle in left)
        require(mark(x,z) not in left and mark(z,y) not in left)
        # x=z as a selected pair and z perpendicular to y; saturate and transfer.
        left.remove(rectangle)
    require(not left)
    return 20+len(labels)
if __name__=='__main__':
    folder=Path(__file__).resolve().parent
    if (folder.parent / "data").is_dir():folder=folder.parent / "data"
    M=json.loads((folder/'lower37.json').read_text())
    steps=json.loads((folder/'proof37.json').read_text())
    print('N:',replay(M,steps),'transfers:',len(steps),'class-pair obligations:',37*36//2)
    for bad in (steps[:-1],steps+steps[:1],[[0,0,0]]+steps):
        try:replay(M,bad)
        except ValueError:pass
        else:raise AssertionError('mutant accepted')
    print('Three deliberately invalid traces rejected.')
