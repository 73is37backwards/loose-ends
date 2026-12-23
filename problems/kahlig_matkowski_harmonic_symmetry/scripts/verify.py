#!/usr/bin/env python3
"""Independent numerical control of the Kahlig--Matkowski example; not a proof."""
import mpmath as mp
from itertools import product
mp.mp.dps = 70
I = [mp.mpf(1)/3 + mp.mpf(i)/(6*122) for i in range(1,122)]
f = lambda x: 1 + (mp.log(x)-x)/2
g = lambda x: x*mp.exp(-x)
Af = lambda x,y: f(x)+y-f(y)
Gg = lambda x,y: y*g(x)/g(y)
raw = lambda x,y: g(Af(x,y))/Af(x,y)*Gg(x,y)
# The defining equation g(z)=raw(x,y) is solved independently by bisection
# on the known interval, not using the claimed closed expression for z.
def inverse_in_interval(w):
    a,b=mp.mpf(1)/3,mp.mpf(1)/2
    for _ in range(245):
        c=(a+b)/2
        if g(c)<w: a=c
        else: b=c
    return (a+b)/2
# Direct identity and all off-diagonal comparisons at high precision.
worst=mp.mpf(0); smallest=mp.inf; pairs=0
for x,y in product(I,repeat=2):
    a=Af(x,y); gg=Gg(x,y); w=raw(x,y)
    assert min(x,y)-mp.eps*8<=a<=max(x,y)+mp.eps*8
    residual=abs(w-mp.sqrt(g(x)*g(y)))
    worst=max(worst,residual)
    assert residual < mp.mpf('1e-66')
    assert abs(w-raw(y,x)) < mp.mpf('1e-66')
    if x==y:
        assert abs(w-g(x)) < mp.mpf('1e-66')
        continue
    assert min(x,y)<a<max(x,y)
    assert min(x,y)<gg<max(x,y)
    assert (a-(x+y)/2)*(x-y)>0
    assert (gg-mp.sqrt(x*y))*(x-y)>0
    # Compare in the strictly increasing g-coordinate; no numerical inversion needed.
    margin=w-g(2*x*y/(x+y))
    assert margin>0
    smallest=min(smallest,margin); pairs+=1
assert pairs==14520
# A distinct independent bisection check, including points close to endpoints.
for x,y in [(I[0],I[-1]),(I[12],I[53]),(I[60],I[61]),(I[60],I[60])]:
    z=inverse_in_interval(raw(x,y))
    assert abs(g(z)-raw(x,y))<mp.mpf('1e-66')
    assert min(x,y)-mp.mpf('1e-66')<=z<=max(x,y)+mp.mpf('1e-66')
    if x!=y: assert z>2*x*y/(x+y)
# Negative control: replacing f by the ordinary arithmetic generator breaks symmetry.
x,y=I[0],I[-1]
mutant=lambda x,y: g((x+y)/2)/((x+y)/2)*Gg(x,y)
assert abs(mutant(x,y)-mutant(y,x)) > mp.mpf('1e-5')
print(f'{pairs} ordered off-diagonal pairs; 121 diagonal cases; four independent inverse checks; mutant rejected')
print('largest product-identity residual:',mp.nstr(worst,6))
print('smallest positive transformed harmonic gap:',mp.nstr(smallest,6))
