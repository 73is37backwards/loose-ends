from itertools import product
from math import comb

def next_gen(G):
    f=max(G,default=0)
    # A numerical semigroup's child removes a minimal generator beyond the Frobenius.
    for a in range(f+1, 2*f+3):
        if all(x in G or a-x in G for x in range(1,a)):
            yield G|{a}

def count_pairs(g,G):
    G=tuple(sorted(G)); ans=0
    for bits in product((False,True),repeat=g):
        J={x for x,b in zip(G,bits) if b}
        Tgap=set(G)
        # Down-closure in the gap poset (i.e. odd ideal closure).
        if all(q in J or x-q in Tgap for x in J for q in G if q<=x):
            ans+=1
    return ans

def valid(G):
    return 0 not in G and all(x in G or a-x in G for a in G for x in range(1,a))

def construction(g):
    out=set()
    for r in range((g+1)//2,g+1):
        for bits in product(range(4),repeat=r):
            A={r+2+i for i,b in enumerate(bits) if b&2}
            if len(A)!=g-r: continue
            J={i+1 for i,b in enumerate(bits) if b&1}
            Tgap=set(range(1,r+1))|A
            o=4*g-2*len(J)+1
            G=frozenset({2*a for a in Tgap}|set(range(1,o,2))|{o+2*a for a in J})
            assert valid(G) and len(G)==3*g
            assert len([a for a in G if a%2==0])==g
            assert G not in out
            out.add(G)
    return len(out)

def main():
    oeis=[1,2,7,23,68,200,615,1764,5060,14626,41785,117573,332475]
    layer=[frozenset()]
    for g,v in enumerate(oeis[:10]):
        exact=sum(count_pairs(g,G) for G in layer)
        lower=sum(2**r*comb(r,g-r) for r in range((g+1)//2,g+1))
        assert exact==v
        assert construction(g)==lower<=exact
        print(g, len(layer), exact, lower)
        layer=[H for G in layer for H in next_gen(G)]
    layer=[frozenset()]
    for n in range(19):
        if n%3==0:
            g=n//3
            exact=sum(sum(a%2==0 for a in G)==g for G in layer)
            assert exact==oeis[g]
            print("literal semigroup population",g,exact)
        if n<18:
            layer=[H for G in layer for H in next_gen(G)]
    # A shift-by-one error in the odd onset must change the odd-gap count.
    g=2; r=2; J={1}
    wrong_o=4*g-2*len(J)-1
    wrong_G={2*a for a in range(1,r+1)}|set(range(1,wrong_o,2))|{wrong_o+2*a for a in J}
    assert sum(a%2 for a in wrong_G)!=2*g
    print("Incorrect odd-onset mutant rejected.")
    print("All checks passed.")
if __name__=="__main__": main()
