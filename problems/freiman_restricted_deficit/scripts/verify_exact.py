"""Supplemental exact finite checks; does not replace the Lean proof."""
from itertools import combinations, product
from random import Random

def subsets(xs, max_size):
    for k in range(1, min(len(xs),max_size)+1):
        for s in combinations(xs,k):
            yield set(s)

def defect(A,B):
    return len(A-B)

def shift(A,h):
    return {a+h for a in A}

def fiber(A,s):
    return {2*a-s for a in A if s-a in A}

def parity(c):
    return sum((x&1)<<i for i,x in enumerate(c))

def check_A_S(A,S):
    n,m=len(A),len(S)
    ds={s:fiber(A,s) for s in S}
    union=set.union(*ds.values())
    D=n*m-len(union)
    delta={s:n-len(ds[s]) for s in S}
    assert sum(delta.values())<=D
    for s,t in combinations(S,2):
        assert len(ds[s]&ds[t])<=D
        assert defect(A,shift(A,t-s))<=delta[s]+delta[t]<=D
        if not (t-s)&1:
            h=(t-s)//2
            assert n<=len(ds[s]&ds[t])+delta[s]+delta[t]+defect(A,shift(A,h))
    if m>=2:
        assert D>0
        d=(m-1).bit_length()
        assert n**(d-1)<2*(16*m*m*D)**d
    return n,m,D

def check_parity(g,L):
    r=len(g)
    vectors=list(product(range(-L,L+1),repeat=r))
    rel=[c for c in vectors if sum(a*b for a,b in zip(c,g))==0]
    # Generate the F2 span, storing a lift for every parity class.
    H={0:(0,)*r}
    for c in rel:
        p=parity(c)
        if p not in H:
            H.update({k^p:tuple(a+b for a,b in zip(v,c)) for k,v in list(H.items())})
    for k,v in H.items():
        assert parity(v)==k
        assert sum(a*b for a,b in zip(v,g))==0
        assert max(map(abs,v),default=0)<=r*L
    centers=[0]+[1<<i for i in range(r)]
    val=[0]+list(g)
    for i,j in combinations(range(r+1),2):
        k=centers[i]^centers[j]
        if k in H:
            ci=[int(i==l+1) for l in range(r)]
            cj=[int(j==l+1) for l in range(r)]
            b=H[k]
            terms=[a-c-z for a,c,z in zip(cj,ci,b)]
            assert all(t%2==0 for t in terms)
            c=[t//2 for t in terms]
            assert 2*sum(a*b for a,b in zip(c,g))==val[j]-val[i]
            assert sum(map(abs,c))<=2+r*r*L
    # Greedy independent coordinate classes in quotient.
    span=set(H); idx=[]
    for i in range(r):
        if (1<<i) not in span:
            idx.append(i)
            span|={s^(1<<i) for s in span}
    assert span==set(range(1<<r))
    if all((x^y) not in H for x,y in combinations(centers,2)):
        assert len(idx)>=(r).bit_length()
    sums={sum(t*g[i] for t,i in zip(ts,idx)) for ts in product(range(L+1),repeat=len(idx))}
    assert len(sums)==(L+1)**len(idx)

def check_box(d,q,m):
    centers=list(product((0,1),repeat=d))[:m]
    M=4*q+3
    code=lambda x: sum(M**i*t for i,t in enumerate(x))
    A={code(a) for a in product(range(q),repeat=d)}
    assert len(A)==q**d
    G=set()
    for v in centers:
        s=tuple(q-1+i for i in v)
        for a in product(range(1,q),repeat=d):
            b=tuple(i-j for i,j in zip(s,a))
            assert all(0<=i<q for i in b)
            G.add((code(a),code(b)))
    assert all(a in A and b in A for a,b in G)
    S={a+b for a,b in G}; D={a-b for a,b in G}
    assert len(S)==m
    assert len(D)==m*(q-1)**d
    assert m*q**d-len(D)<=m*d*q**(d-1)

if __name__=="__main__":
    cases=0
    for A in subsets(list(range(-3,4)),7):
        S_all=sorted({a+b for a in A for b in A})
        for S in subsets(S_all,5):
            check_A_S(A,S)
            cases+=1
    print("reflection and upper checks",cases)
    rnd=Random(610); cases=0
    for r in range(1,6):
        for L in range(4):
            for _ in range(24):
                g=tuple(rnd.sample([i for i in range(-20,21) if i],r))
                check_parity(g,L)
                cases+=1
    print("short relation / parity quotient / distinct box checks",cases)
    cases=0
    for d in range(1,5):
        for q in range(2,7):
            for m in range(2,2**d+1):
                check_box(d,q,m); cases+=1
    print("radix-coded lower construction checks",cases)
    # Negative controls: parity collisions exist if very short g-relations are ignored,
    # and unrestricted shifts need not have many overlaps.
    g=(1,2); L=2
    bad_sums={sum(t*a for t,a in zip(ts,g)) for ts in product(range(L+1),repeat=2)}
    assert len(bad_sums)<(L+1)**2 and parity((2,-1))!=0
    assert not (set(range(5)) & shift(set(range(5)),9))
    # Radix choice M=1 fails coordinate injection.
    assert (0,1)!=(1,0) and sum((0,1))==sum((1,0))
    print("negative controls",3)
