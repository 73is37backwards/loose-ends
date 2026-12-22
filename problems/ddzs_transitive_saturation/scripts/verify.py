"""Verify the (5,5) certificate directly on ordered triples.  No SAT solver required.

The program checks the 19-vertex colouring, derives a contradiction for each of the 20 insertion
gaps on its own, and then checks every line of ../certificate.txt: old colours are read from the
witness (1 = red, 0 = blue), other premises must have been deduced earlier in the same gap, and
each step must follow from the cited rule.

Usage: python3 verify.py            (about one second)
Expected output:
  One-bit mutation rejected.
  19 vertices; 3876 transitivity conditions; 11628 monotone 5-tuples.
  20 gaps rejected. Forced steps including final contradiction: [2, 4, 8, 7, 12, ...]
  certificate.txt: 20 gaps and 157 steps verified; altered copy rejected.
"""
from itertools import combinations as choose, product
from pathlib import Path
import functools
import random
import re

HEX='1020302034701df78c02ffdf77fc03000043fc102004fffdf78d7effdf7ffe014ffe5bfdf4fffdff8d7ffffffffe004ffe5bfdffffc601ffffffff00000021fe48c00e01f77fe000000423c0ffffffff80003f93ff25f77fe00000043bc0ffc00000000780000000000005ffe5ffdffe4ffcb25fe4ffc7f000f'
def model(n=19):
    triples=list(choose(range(n),3))
    bits=format(int(HEX,16),'0%db'%len(triples))
    return dict(zip(triples,map(int,bits),strict=True))

def groups(P):
    for a,b,c,d in choose(P,4):
        yield 't', ((a,b,c),(a,b,d),(a,c,d),(b,c,d))
    for a,b,c,d,e in choose(P,5):
        yield 'p', ((a,b,c),(b,c,d),(c,d,e))
def fits(tag, xs):
    if tag=='t':
        v,w,x,y=xs
        return v!=y or v==w==x
    a,b,c=xs
    return a!=b or b!=c
@functools.lru_cache(None)
def force(tag, pat):
    vals=[t for t in product((0,1),repeat=len(pat)) if fits(tag,t) and all(x==-1 or x==v for x,v in zip(pat,t))]
    if not vals:
        return None
    return [(j,vals[0][j]) for j,x in enumerate(pat) if x==-1 and all(v[j]==vals[0][j] for v in vals)]
def minimize(tag,pat,i,val):
    for m in range(0,len(pat)+1):
        for ix in choose([j for j in range(len(pat)) if pat[j]>=0],m):
            pp=tuple(x if j in ix else -1 for j,x in enumerate(pat))
            f=force(tag,pp)
            if (i<0 and f is None) or (i>=0 and f is not None and (i,val) in f): return ix
    raise AssertionError
def derive(sub,s,old,seed):
    # old vertices retain original labels, extra point -1 inserted at a gap.
    P=list(sub); P.insert(sum(x<s for x in sub),-1)
    constraints=[r for r in groups(P) if any(-1 in t for t in r[1])]
    if seed: random.Random(seed).shuffle(constraints)
    V=old.copy(); proof={}
    while True:
        news=0
        for tag,ts in constraints:
            pat=tuple(V.get(t,-1) for t in ts)
            f=force(tag,pat)
            if f is None:
                ix=minimize(tag,pat,-1,0)
                proof[None]=(tag,ts,ix,pat,-1,0)
                order=[]
                def visit(t):
                    if t is not None and t in old: return
                    if t in order:return
                    a,tx,ii,b,ii0,v=proof[t]
                    for j in ii:visit(tx[j])
                    order.append(t)
                visit(None)
                return [proof[t] for t in order]
            for i,val in f:
                t=ts[i]
                if t in V: continue
                ix=minimize(tag,pat,i,val)
                V[t]=val;proof[t]=(tag,ts,ix,pat,i,val);news+=1
        if not news:return None
def check():
    old=model()
    assert len(old)==969 and all(fits(tag,[old[t] for t in ts]) for tag,ts in groups(range(19)))
    result=[]
    for s in range(20):
        p=derive(range(19),s,old,0)
        assert p is not None,(s,'no unit contradiction')
        result.append(p)
    return result
def check_text(text):
    """Check the written certificate; return the numbers of gaps and steps."""
    old=model(); steps=0
    parts=re.split(r'^Gap (\d+): insert x after (\d+) old vertices\.$',text,flags=re.M)[1:]
    assert [(int(a),int(b)) for a,b in zip(parts[::3],parts[1::3])]==[(s,s) for s in range(20)]
    for s,body in zip(range(20),parts[2::3]):
        position=lambda v:s-0.5 if v=='x' else int(v)
        known={}; done=False
        for line in filter(str.strip,body.splitlines()):
            tag,verts,premises,result=re.fullmatch(
                r'\s*\d+\. ([PT]) \[([^]]*)\]: (.*) => (.*)',line).groups()
            verts=verts.split()
            assert not done and len(verts)=={'P':5,'T':4}[tag]
            assert verts==sorted(verts,key=position) and len(set(verts))==len(verts),line
            if tag=='P': triples=[tuple(verts[i:i+3]) for i in range(3)]
            else: triples=list(choose(verts,3))
            colour=lambda c:{'red':1,'blue':0}[c]
            pattern=dict.fromkeys(triples,-1)
            def read(item):
                t,c=re.fullmatch(r'\((.*)\)=(red|blue)',item).groups()
                return tuple(t.split(',')),colour(c)
            for t,c in map(read,premises.split('; ')):
                actual=known.get(t) if 'x' in t else old[tuple(map(int,t))]
                assert t in pattern and actual==c,(s,line)
                pattern[t]=c
            forced=force({'P':'p','T':'t'}[tag],tuple(pattern.values()))
            steps+=1
            if result=='contradiction':
                assert forced is None,(s,line); done=True
            else:
                t,c=read(result)
                assert 'x' in t and forced is not None and (triples.index(t),c) in forced,(s,line)
                known[t]=c
        assert done,(s,'no contradiction reached')
    return 20,steps
if __name__=='__main__':
    mutant = model()
    mutant[0, 1, 2] ^= 1
    assert not all(fits(tag,[mutant[t] for t in ts])
                   for tag,ts in groups(range(19))), 'corrupted input should fail'
    p=check()
    print('One-bit mutation rejected.')
    print('19 vertices; 3876 transitivity conditions; 11628 monotone 5-tuples.')
    print('20 gaps rejected. Forced steps including final contradiction:', [len(z) for z in p])
    text=(Path(__file__).resolve().parent.parent/'certificate.txt').read_text()
    gaps,steps=check_text(text)
    try: check_text(text.replace('=> (x,0,1)=blue','=> (x,0,1)=red',1))
    except AssertionError: pass
    else: raise AssertionError('altered certificate accepted')
    print(f'certificate.txt: {gaps} gaps and {steps} steps verified; altered copy rejected.')
