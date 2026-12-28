#!/usr/bin/env python3
"""Independent exact regression check of the coprime rank-word formulas.

This checks k=3,...,26 by direct window ranks, not by using Lean's rank
formula or by searching for palette colorings. It is not the universal proof.
"""
from math import gcd


def physical_tape(ranks, k):
    n = len(ranks)
    assert sorted(ranks) == list(range(1, n + 1))

    def rank(i, v):
        return 1 + sum(ranks[(i + j) % n] < ranks[v] for j in range(k))

    return [(rank(i, i), rank((i + 1) % n, (i + k) % n)) for i in range(n)]


def chain_tape(P, k):
    n = len(P)
    assert gcd(k, n) == 1
    ranks = [0] * n
    for t, p in enumerate(P):
        ranks[t * k % n] = p
    return physical_tape(ranks, k)


def unequal(tape):
    return [(i, pair) for i, pair in enumerate(tape) if pair[0] != pair[1]]


def check():
    count = 0
    for k in range(3, 27):
        for r in list(range(2, k)) + [k + 1]:
            if gcd(k, r) != 1:
                continue
            n = k + r
            inv = pow(k, -1, n)
            D = {a * inv % n for a in range(1, r)}

            def f(s):
                return s - sum(d < s for d in D)

            assert f(1) == 1 and f(n - 1) == k
            assert all(f(s + 1) - f(s) in (0, 1) for s in range(1, n - 1))
            # All block reversal targets in the interior.
            for s in range(1, n):
                j = f(s)
                if not 2 <= j < k:
                    continue
                P = [s - t if t < s else t + 1 for t in range(n)]
                tape = chain_tape(P, k)
                assert unequal(tape) == sorted([((s - 1) * k % n, (1, j)), (r, (k, j))])
                assert sorted(a for i, (a, b) in enumerate(tape) if i not in {(s-1)*k % n, r}) == sorted(f(x) for x in range(1, n) if x != s)
                count += 1
            # Reflected monotone order, including the selected endpoint diagonals.
            tape = chain_tape(list(range(n, 0, -1)), k)
            assert unequal(tape) == [(r, (1, k))]
            assert tape[2*r % n] == (1, 1) and tape[0] == (k, k)
            assert n - 1 - ((2*r % n-r) % n) == k-1
            assert (-r) % n - 1 == k-1
            count += 1
            # Three-arrow witness: ordinary minimum residues, and LSZ Lemma 5.10's
            # order at the first admissible residue-one length (both parities).
            if r < k:
                tape = chain_tape([n, 2] + list(range(3, n)) + [1], k)
                expected = [(0, (k, 2)), (r, (1, k)), (2*r, (k-1, 1))]
            else:
                order = [0, k+1] + [v for j in range(k-1, 1, -1) for v in (j, k+j)] + [1, k, 2*k]
                ranks = [0] * n
                for rank, v in enumerate(order, 1):
                    ranks[v] = rank
                tape = physical_tape(ranks, k)
                expected = [(0, (1, k)), (1, (k-1, 1)), (2*k, (k, 2))]
            assert unequal(tape) == expected, (k, r, unequal(tape), expected)
            count += 1
    # Deliberately wrong mutant: the unreflected monotone chain order cannot
    # realize the claimed reflected endpoint arrow in the k=5,r=2 example.
    wrong = chain_tape(list(range(1, 8)), 5)
    assert unequal(wrong) != [(2, (1, 5))]
    print(f"PASS {count} exact rank-tape cases and the reflection negative control")


if __name__ == "__main__":
    check()
