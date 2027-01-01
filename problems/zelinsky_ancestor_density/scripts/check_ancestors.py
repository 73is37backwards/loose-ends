#!/usr/bin/env python3
"""Exhaustive finite check of the generator arithmetic and odd-ancestor obstruction.

The criterion of Abel–Lauer–Redi is used to enumerate all direct edges
between positive integers up to the stated bound. This is supplementary
evidence, not a proof of the asymptotic theorem.
"""
from argparse import ArgumentParser
from math import isqrt, prod


def check(limit):
    spf = list(range(limit + 1))
    for p in range(2, isqrt(limit) + 1):
        if spf[p] == p:
            for n in range(p * p, limit + 1, p):
                if spf[n] == n:
                    spf[n] = p

    def factors(n):
        out = []
        while n > 1:
            p, e = spf[n], 0
            while n % p == 0:
                e += 1
                n //= p
            out.append((p, e))
        return out

    def obstruction_holds(n):
        """For even n: e+1 divides the square part of the odd part, e = v_2(n)."""
        fs = factors(n)
        e = next(e for p, e in fs if p == 2)
        v2 = prod(p ** (2 * (a // 2)) for p, a in fs if p != 2)
        return v2 % (e + 1) == 0

    tau = [0] + [prod(e + 1 for _, e in factors(n)) for n in range(1, limit + 1)]
    is_tau = [False] + [n % tau[n] == 0 for n in range(1, limit + 1)]
    odd_ancestor = [False] * (limit + 1)
    edges = even_descendants = odd_descendants = 0
    for n in range(1, limit + 1):
        if not is_tau[n]:
            continue
        fs = factors(n)
        pp = [p ** e for p, e in fs]
        for mask in range(1, 1 << len(fs)):
            new = [i for i in range(len(fs)) if mask >> i & 1]
            m = n // prod(pp[i] for i in new)
            k = tau[m] * prod(fs[i][1] + 1 for i in new)
            if is_tau[m] and m % k == 0:
                assert m < n and tau[n] == k
                edges += 1
                if m % 2 or odd_ancestor[m]:
                    odd_ancestor[n] = True
        if n % 2:
            assert all(e % 2 == 0 for _, e in fs)
            odd_descendants += odd_ancestor[n]
        elif odd_ancestor[n]:
            even_descendants += 1
            assert obstruction_holds(n)
    if limit >= 180:
        # Positive witnesses, and a negative control for the obstruction test.
        assert is_tau[9] and is_tau[36] and is_tau[180]
        assert odd_ancestor[36] and odd_ancestor[180]
        assert is_tau[8] and not odd_ancestor[8]
        # 8 has no odd ancestor, and the same test must reject it.
        assert obstruction_holds(36) and not obstruction_holds(8)
    print(f"Checked n <= {limit}: {sum(is_tau)} tau numbers, {edges} direct generator edges.")
    print(f"Odd-ancestor descendants: {odd_descendants} odd, {even_descendants} even.")
    print("Odd part square and even-descendant divisibility: PASS.")
    if limit >= 180:
        print("Witness chain 9 -> 36 -> 180 and obstruction at 8: PASS.")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--limit", type=int, default=20000)
    args = parser.parse_args()
    if args.limit < 1:
        parser.error("limit must be positive")
    check(args.limit)
