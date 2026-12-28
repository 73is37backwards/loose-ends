#!/usr/bin/env python3
"""Direct rank checks for the large-divisor block construction (§6).

Finite test: quotient sizes 2<=K<=12, every coprime K<N<2K;
t in {2,4,6}, buffer size L in {1,2}, both target orders. This is
not a test of the asymptotic parameter-selection inequalities.
"""
from bisect import bisect_left, insort
from math import gcd


def physical_tape(order, k):
    n = len(order)
    assert sorted(order) == list(range(n))
    rank = [0] * n
    for a, v in enumerate(order):
        rank[v] = a
    W = sorted(rank[:k])
    tape = []
    for i, a in enumerate(rank):
        b = rank[(i+k) % n]
        x = bisect_left(W, a)
        assert W[x] == a
        W.pop(x)
        y = bisect_left(W, b)
        insort(W, b)
        tape.append((x+1, y+1))
    return tape


def check_instance(K, N, t, L, j_lower, mutant=False):
    g1, g2, g3 = 5, 9, 6
    c = 2*L*(2*t+2)
    d = g1+g2+g3+2*t+2+c
    k, n = d*K, d*N
    R = N-K
    G1 = list(range(0, g1))
    G2 = list(range(g1, g1+g2))
    G3 = list(range(g1+g2, g1+g2+g3))
    active = [g1+g2+g3+L+a*(2*L+1) for a in range(2*t+2)]
    H, B = active[:t], active[t:2*t]
    m1, m2 = active[-2:]

    def group(C, wrap=0):
        # Increasing chain level, decreasing physical class within a level.
        C = sorted(C, reverse=not mutant)
        return [((wrap+l*K) % N)*d+x for l in range(1, N+1) for x in C]

    Hord = group(H)
    H0, Hplus = Hord[:-3*t//2], Hord[-3*t//2:]
    Bord = group(B)[::-1]
    Bminus, B0 = Bord[:3*t//2], Bord[3*t//2:]
    M1, M2 = group([m1]), group([m2])
    z1, z2 = K-1, K//2
    window = {q*d+m for q in range(K) for m in (m1,m2)}

    def first_cut(order, z):
        count = 0
        for i, v in enumerate(order):
            if count == z:
                return i
            count += v in window
        assert count == z
        return len(order)

    q1 = first_cut(M1, z1)
    q2 = N-first_cut(M2[::-1], z2)
    M1minus, M1plus = M1[:q1], M1[q1:]
    M2minus, M2plus = M2[:q2], M2[q2:]
    aux = []
    active_rows = {}
    for i, a in enumerate(active):
        if a in H+B:
            b = i % t
            row = (2*R if b<t//2 else R) % N
        else:
            cut = q1 if a == m1 else q2
            row = (cut*K) % N
        active_rows[a] = {0, row}
        wrap = next(q for q in range(N) if q not in active_rows[a])
        for x in range(a-L, a+L+1):
            if x != a:
                aux.extend(group([x], wrap))
    X1, X2 = (H0,B0) if j_lower else (B0,H0)
    order = Bminus+group(G1)+M1minus+X1+M1plus+aux+group(G2)+M2minus+X2+M2plus+group(G3)+Hplus
    tape = physical_tape(order, k)
    if j_lower:
        j = 1+3*t//2+K*g1+z1
        u = k-t//2-K*g3-z2
    else:
        u = K*t+K*g1+z1
        j = k-K*t+1-K*g3-z2
    for b,a in enumerate(H):
        assert tape[a] == (k,j)
        row = (2*R if b<t//2 else R) % N
        s = t+b if b<t//2 else b
        arrow = tape[row*d+a]
        assert arrow[1] == k-s and arrow[0] != arrow[1]
    for b,a in enumerate(B):
        assert tape[a] == (1,u)
        row = (2*R if b<t//2 else R) % N
        s = t+b if b<t//2 else b
        arrow = tape[row*d+a]
        assert arrow[1] == 1+s and arrow[0] != arrow[1]
    for a in active:
        for q in range(N):
            i = q*d+a
            if tape[i][0] != tape[i][1]:
                assert q in active_rows[a]
                for h in range(1,L+1):
                    for p in ((i-h)%n,(i+h)%n):
                        assert tape[p][0] == tape[p][1]
    for a in G1+G2+G3:
        for q in range(1,N):
            assert tape[q*d+a][0] == tape[q*d+a][1]
    for a in G1:
        assert tape[a][1] == 3*t//2+1
    for a in G3:
        assert tape[a][0] == k-3*t//2


def main():
    count=0
    for K in range(2,13):
        for N in range(K+1,2*K):
            if gcd(K,N)==1:
                for t in (2,4,6):
                    for L in (1,2):
                        for j_lower in (False,True):
                            check_instance(K,N,t,L,j_lower)
                            count+=1
    try:
        check_instance(2,3,2,1,True,mutant=True)
    except AssertionError:
        pass
    else:
        raise AssertionError('The within-level-order negative control passed unexpectedly')
    print(f'PASS {count} exact block-layout cases and the within-level-order negative control')


if __name__ == '__main__':
    main()
