"""Check the known order-11 witness using explicit six-vertex permutations.

Run: python3 check_witness.py. No dependencies; exits 0 on success.
The controls remove or add an edge, neither of which preserves saturation.
"""
from itertools import combinations, permutations


def decode(s):
    n = ord(s[0]) - 63
    bits = "".join(f"{ord(c) - 63:06b}" for c in s[1:])
    pairs = ((i, j) for j in range(1, n) for i in range(j))
    return n, {p for p, b in zip(pairs, bits) if b == "1"}


def saturated(n, edges):
    def has(a, b):
        return (min(a, b), max(a, b)) in edges

    for a, b in combinations(range(n), 2):
        witnessed = any(
            all(has(x, y) for x, y in zip((a,) + p, p + (b,)))
            for p in permutations((u for u in range(n) if u not in (a, b)), 4)
        )
        if witnessed == has(a, b):
            return False
    return True


def marked_thread(n, edges):
    nbr = [set() for _ in range(n)]
    for a, b in edges:
        nbr[a].add(b)
        nbr[b].add(a)
    for u, v in edges:
        if len(nbr[u]) == 2 or len(nbr[v]) == 2:
            continue
        for a in nbr[u] - {v}:
            seen, prev, cur = {u}, u, a
            for _ in range(3):
                if len(nbr[cur]) != 2 or cur in seen:
                    break
                seen.add(cur)
                prev, cur = cur, next(iter(nbr[cur] - {prev}))
            else:
                if cur == v:
                    return True
    return False


if __name__ == "__main__":
    n, edges = decode("J?AAD?W]?{?")
    assert (n, len(edges)) == (11, 14)
    assert saturated(n, edges)
    assert not marked_thread(n, edges)
    assert all(not saturated(n, edges - {e}) for e in edges)
    assert all(not saturated(n, edges | {e})
               for e in combinations(range(n), 2) if e not in edges)
    print("order 11, size 14: saturation confirmed; no adjacent-anchor four-edge thread")
    print("55 single-edge mutations: all rejected")
