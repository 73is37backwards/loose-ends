"""Independent exact trace using polynomial expansion, not simplified matrix formulas."""
from math import comb

def step(s,r):
    x,p=s
    Q=[0]*5
    for i,c in enumerate(p):
        for j in range(i+1):
            if i+j<5:
                Q[i+j]=(Q[i+j]+c*comb(i,j)*2**(i-j))%16
    z=[(2*Q[i+1]+3*Q[i]+(Q[i-1] if i else 0))%16 for i in range(4)]
    y=((r+1)*x+2*p[0])%32
    if r:
        z=[(z[0]+x+2*p[0])%16]+[(z[i]+z[i-1])%16 for i in range(1,4)]
    return y,z

def word(s,w):
    for r in w:s=step(s,int(r))
    return s

v=word((1,[0,0,0,0]),'1'+'0'*8)
w=word(v,'1011'+'0'*8)
assert v==(10,[13,3,13,3]); assert w==(30,[11,5,11,5])
for seed in [(2,[1,0,0,0]),word(v,'1011')]:
    print('zero trace',[(i,word(seed,'0'*i)) for i in range(7)])
for suffix in ['','1','0','110']:
    print('suffix',repr(suffix),word(v,suffix))
assert [word(v,s)[0] for s in ['','1','0','110']]==[10,14,4,12]
assert word(v,'00')==v and word(w,'00')==w
assert (v[0]+v[1][0])%16==7 and (w[0]+w[1][0])%16==9
print('PASS')
