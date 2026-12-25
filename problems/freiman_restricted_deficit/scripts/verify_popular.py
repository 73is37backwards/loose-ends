"""Exact finite checks of punctured boxes, tie freedom, sparse padding and power bounds."""
from collections import Counter
from itertools import product, combinations

intervals = boxes = subsets = padding_steps = arithmetic = 0
for N in range(3, 101):
    I = set(range(-N, N)) - {0}
    q = 2*N - 1
    R = Counter(a+b for a in I for b in I)
    assert len(I) == q
    assert max(R.values()) == q-1
    assert {s for s, r in R.items() if r == q-1} == {-1, 0}
    assert all(r <= q-2 for s, r in R.items() if s not in {-1, 0})
    intervals += 1

for N, d in [(3,1),(3,2),(3,3),(3,4),(4,1),(4,2),(4,3),(5,1),(5,2),(6,2)]:
    q = 2*N-1
    M = 4*N+3
    I = tuple(set(range(-N, N)) - {0})
    def code(v):
        return sum(x*M**i for i,x in enumerate(v))
    A = {code(v) for v in product(I,repeat=d)}
    assert len(A)==q**d
    top = {code(v) for v in product((-1,0),repeat=d)}
    assert len(top)==2**d
    R = Counter(a+b for a in A for b in A)
    L = (q-1)**d
    assert max(R.values())==L
    assert {s for s,r in R.items() if r==L}==top
    D = {s:{2*a-s for a in A if s-a in A} for s in top}
    assert all(len(D[s])==L for s in top)
    assert all(not D[s]&D[t] for s,t in combinations(top,2))
    ts=sorted(top)
    # Exhaustive subsets through d=3, representative extremes for d=4.
    for m in range(1,len(ts)+1):
        choices=combinations(ts,m) if d<=3 else (ts[:m],ts[-m:])
        for S in choices:
            assert len(set.union(*(D[s] for s in S)))==m*L
            subsets += 1
    old_A=set(A)
    old_R=dict(R)
    for _ in range(5):
        x=3*max(map(abs,A))+1
        assert x not in A
        # Independently recompute from actual padded pairs,
        # not relying on the asserted padding lemma.
        A.add(x)
        R2=Counter(a+b for a in A for b in A)
        assert all(R2[s]==r for s,r in R.items())
        assert all(r<=2 for s,r in R2.items() if s not in R)
        assert {s for s,r in R2.items() if r==L}==top if L>2 else True
        assert all({2*a-s for a in A if s-a in A}==D[s] for s in top)
        R=R2
        padding_steps += 1
    assert len(A)==len(old_A)+5
    assert all(R[s]==r for s,r in old_R.items())
    boxes += 1

# Test the real-power estimates via equivalent exact integer powers.
for d in range(1,9):
    for q in range(5,70,2):
        for n in {q**d,q**d+1,(q+1)**d,(q+2)**d-1}:
            assert q**d<=n<(q+2)**d
            for m in range(2,2**d+1):
                D=m*(q-1)**d
                delta=m*n-D
                assert delta>0
                assert delta**d <= (3*m*d)**d * n**(d-1)
                # Independent check of discrete upper bound for these examples.
                if 2**(d-1)<m:
                    assert n**(d-1)<2*(16*m*m*delta)**d
                arithmetic += 1
print(f"Verified {intervals} intervals, {boxes} integer boxes, {subsets} top-fiber subsets, "
      f"{padding_steps} actual padding steps, {arithmetic} exact arithmetic examples.")
