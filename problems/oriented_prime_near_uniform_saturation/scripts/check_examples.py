"""Replay eight literal saturation witnesses and reject four mutants.

Checks examples independently of the alignment proof; it does not prove a minimum.
Run with Python 3; no third-party packages are needed (about ten seconds).
Expected output: eight numeric rows, the last one "5 2 27 250 202", and four "mutant ..." lines
saying why each damaged host is rejected. Any other outcome raises an AssertionError.
"""
from itertools import combinations
from functools import lru_cache


def tour(q, i, j):
    return 0 < (j - i) % q <= (q - 1) // 2


def build(q, s, fill, padding, base=tour):
    return [{j for j in range(q*s) if (base(q, i//s, j//s)
             or fill and i//s == j//s and i < j)} if i < q*s else set()
            for i in range(q*s+padding)]


def positions(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b


def bitset(vertices):
    return sum(1 << v for v in vertices)


def forbidden(host, q, s, u, base=tour):
    """Return one literal witness, or None, using branch and bound on copies."""
    n = len(host)
    w = (u,) + (s,) * (q - 1)
    out = tuple(bitset(js) for js in host)
    inc = tuple(bitset(i for i, js in enumerate(host) if j in js) for j in range(n))
    active = bitset(i for i in range(n) if out[i] or inc[i])
    if active.bit_count() < sum(w) + 2:
        return None
    arcs = [(x,y) for x, js in enumerate(host) for y in js]
    order = tuple(sorted(range(q), key=lambda k: (-w[k], k)))

    @lru_cache(maxsize=None)
    def recurse(depth, used, masks):
        if depth == q:
            for a, b in arcs:
                if ((used >> a) & 1) == 0 == ((used >> b) & 1):
                    return [], (a,b)
            return None
        i = order[depth]
        for cand in combinations(positions(masks[0]), w[i]):
            cm = bitset(cand)
            # Initially iterate over all sets. Future masks check the required
            # direction between every pair of selected vertices in different
            # pattern classes. No check is made inside a class.
            news = []
            for j, old in zip(order[depth+1:], masks[1:]):
                outwards = base(q, i, j)
                m = old & ~cm
                directions = out if outwards else inc
                for a in cand:
                    m &= directions[a]
                if m.bit_count() < w[j]:
                    break
                news.append(m)
            else:
                found = recurse(depth+1, used|cm, tuple(news))
                if found is not None:
                    classes, arc = found
                    return [(i, cand), *classes], arc
        return None

    ans = recurse(0, 0, (active,)*q)
    if ans is not None:
        classes, extra = ans
        parts = dict(classes)
        used = set()
        for i, cls in parts.items():
            assert len(cls) == w[i] and not (set(cls) & used)
            used.update(cls)
            for j in parts:
                if base(q, i, j):
                    assert all(b in host[a] for a in cls for b in parts[j])
        a,b = extra
        assert a not in used and b not in used and b in host[a]
    return ans


def saturated(host, q, s, u, base=tour):
    n = len(host)
    assert all(x != y and x not in host[y] for x in range(n) for y in host[x])
    w = forbidden(host, q, s, u, base)
    if w is not None:
        return False, ("already contains forbidden pattern", w)
    tried = 0
    for a in range(n):
        for b in range(n):
            if a == b or a in host[b] or b in host[a]:
                continue
            host[a].add(b)
            found = forbidden(host, q, s, u, base)
            host[a].remove(b)
            if found is None:
                return False, ("insertion failed", (a,b))
            tried += 1
    return True, tried


def main():
    for q in (3,5):
        for t in (1,2):
            u = 3
            s = u+t
            fill = t == 1
            for pad in (0,2):
                h = build(q,s,fill,pad)
                count = sum(map(len, h))
                expected = q*s*(q*s-1)//2 if fill else q*(q-1)//2*s*s
                assert count == expected
                sat, tried = saturated(h,q,s,u)
                assert sat, tried
                print(q,t,len(h),count,tried,flush=True)
            mutant = build(q,s,fill,2)
            if fill:
                mutant[0].remove(1)
            else:
                mutant[0].add(1)
            sat, evidence = saturated(mutant,q,s,u)
            assert not sat
            print("mutant", q, t, evidence[0], flush=True)

if __name__ == "__main__":
    main()
