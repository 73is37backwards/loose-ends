"""Independent exact checks of the local digit constructions.
The proof can require very large shifts, so we verify the local identities
without materializing the tower-size inputs in the final backward transfer.
"""
from itertools import product
import random


def D(n,b):
    s=0
    while n:
        n,r=divmod(n,b);s+=r*r
    return s


def S(n,b,c): return c+D(n,b)


def gap_reduce(x,y,b,c):
    h=b-1;w=y-x;e=w%2
    j=next(j for j in range(h//2) if (2*j+1+D(w-1,b)+e)%h==0)
    r=1
    while b**r<=max(x,w-1) or h*h*r<=2*j+1+D(w-1,b):r+=1
    a=(j+1)*b**r-1-x
    u,v=sorted([S(x+a,b,c),S(y+a,b,c)])
    assert v-u==r*h*h-2*j-1-D(w-1,b)>0
    assert (v-u)%h==e
    z=(v-u-e)//h
    R=1
    while b**R<=max(u,b*z+e):R+=1
    shift=b**R+z-u
    assert shift>=0
    U,V=S(u+shift,b,c),S(v+shift,b,c)
    assert V-U==e
    return U,V


def digits(b,c,delta):
    h=b-1;k=next(k for k in range(h//2) if (delta-2*k+1)%h==0)
    L=4*k+1
    start=0
    while b**start<c+1:start+=1
    X=sum(b**i for i in range(start,start+L))
    Y0=sum(b**i for i in range(delta))+2*sum(b**i for i in range(delta,delta+k))
    residue=next(i for i in range(h) if (Y0+pow(b,i,h*h)-X+1)%(h*h)==0)
    t=residue
    while t<delta+k or Y0+b**t<=X:t+=h
    Y=Y0+b**t
    assert 0<Y-X and (Y-X+1)%(h*h)==0
    assert D(X,b)==L and D(Y,b)==L+delta and X>=c+1
    return X,Y,L


def main():
    rng=random.Random(14100297)
    pairs=0; targets=0
    for b,c in product(range(3,26,2),range(1,28,2)):
        for w in range(1,40):
            x=rng.randint(1,100000)
            gap_reduce(x,x+w,b,c);pairs+=1
        for delta in range(1,51,2):
            X,Y,L=digits(b,c,delta)
            assert S(Y,b,c)-S(X,b,c)==delta
            targets+=1
    print(f'{pairs} exact pair-reduction checks and {targets} exact target digit constructions; zero failures.')


if __name__=='__main__':main()
