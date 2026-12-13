"""Independent finite checks for the two elementary constructions.

Run python3 verify.py; use --wrong to test rejection of changed edges.
"""
from functools import lru_cache


def build(ell, m, n, s=None):
    if s is None:
        a = ell // 2
        # Core labels are pair indices, ordered as U,V and X,Y.
        u, y = 0, a
        E = {(i, j) for i in range(ell) for j in range(ell)
             if not (i < a <= j)}
    else:
        assert 2 <= s and 3*s <= ell
        q, r = divmod(ell-s-1, 2*s-1)
        sizes = [q+1]*r + [q]*(2*s-1-r)
        labels = [-1]*s + [-2]  # S; singleton
        for g, k in enumerate(sizes):
            labels.extend([g]*k)
        assert len(labels) == ell
        u = y = s
        E = {(i, j) for i in range(ell) for j in range(ell)
             if -1 in (labels[i], labels[j])
             or (labels[i] >= 0 and labels[i] == labels[j])}
        assert len(E) == 2*s*ell-s*s + sum(k*k for k in sizes)
    E |= {(i, y) for i in range(ell, m)}
    E |= {(u, j) for j in range(ell, n)}
    return E


def check(ell, m, n, E):
    adj = [0]*(m+n)
    for i, j in E:
        adj[i] |= 1 << (m+j)
        adj[m+j] |= 1 << i
    active = sum(1 << v for v, a in enumerate(adj) if a.bit_count() >= 2)

    def has_path(src, dst, allowed):
        want = 2*ell-2  # vertices between endpoints
        lo = 1 << dst
        base = (1 << src) | lo
        @lru_cache(None)
        def run(v, used, left):
            if not left:
                return bool(adj[v] & lo)
            cand = adj[v] & allowed & ~used
            while cand:
                w = cand & -cand
                cand ^= w
                if run(w.bit_length()-1, used | w, left-1):
                    return True
            return False
        ret = run(src, base, want)
        run.cache_clear()
        return ret

    for i in range(m):
        for j in range(n):
            found = has_path(i, m+j, active)
            if found == ((i, j) in E):
                raise AssertionError((ell, m, n, i, j, found))
    return m*n-len(E)


if __name__ == '__main__':
    import sys
    if sys.argv[1:] == ['--wrong']:
        E = build(4, 6, 6)
        gap = next((i, j) for i in range(6) for j in range(6) if (i, j) not in E)
        for name, bad in [('removed edge', E - {min(E)}), ('added gap', E | {gap})]:
            try:
                check(4, 6, 6, bad)
            except AssertionError:
                print(f'Rejected: {name}')
            else:
                raise RuntimeError(f'Bad graph accepted: {name}')
        sys.exit(0)
    if sys.argv[1:]:
        sys.exit('Usage: python3 verify.py [--wrong]')
    tests = covered = 0
    for ell in range(4, 10):
        for m, n in [(ell+2, ell+2), (ell+2, ell+4), (ell+5, ell+3)]:
            for s in [None, *range(2, ell//3+1)]:
                E = build(ell, m, n, s)
                missing = check(ell, m, n, E)
                print(f'ell={ell} host={m}x{n} s={s} edges={len(E)} missing={missing}: OK')
                tests += 1
                covered += missing
    print(f'{tests} hosts/constructions, {covered} missing edges')
