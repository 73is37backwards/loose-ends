#!/usr/bin/env python3
"""Independent exact verifier for the finite arithmetic witness blocks in FiniteCases.lean."""
from collections import Counter
from math import comb, gcd, isqrt, prod
from pathlib import Path
import re
import sys


def prime(p):
    return p >= 2 and all(p%d != 0 for d in range(2, isqrt(p)+1))


def phi(k, R):
    return sum(comb(k-1,j)*comb(k+1,j+1) for j in range(R))


def check(R, m, w):
    a,p,e = w
    k = R*((R+1)*m+2)
    M = k+a+1
    f = phi(k,R)
    assert 5<=R<=23 and m>=2 and k<10000
    assert 4*(R-1)*k < (a+1)*(a+2)
    if p == 0:
        q = e
        assert q > 1 and f%q == 0
        for b in range((M+99)//100):
            assert gcd(q, prod(range(100*b+1, 100*b+101))) == 1
        return 'coprime-divisor'
    assert prime(p) and f%p == 0
    if f%(p*p) == 0:
        return 'square-divisor'
    assert p**e <= k and M < p**(e+1)
    return 'skipped-power'


def parse(path):
    text = Path(path).read_text()
    rows = {}
    for match in re.finditer(r'private def w_(\d+)_(\d+) : List \(ℕ × ℕ × ℕ\) := \[(.*?)\]', text):
        R,offset = map(int, match.groups()[:2])
        ws = [tuple(map(int,t)) for t in re.findall(r'\((\d+),(\d+),(\d+)\)', match[3])]
        for i,w in enumerate(ws):
            key = R,offset+i+2
            assert key not in rows
            rows[key] = w
    return rows


def main(path):
    rows = parse(path)
    expected = {(R,m) for R in range(5,24) for m in range(2,10000) if R*((R+1)*m+2)<10000}
    assert set(rows) == expected and len(rows)==1550
    counts = Counter(check(R,m,w) for (R,m),w in rows.items())
    assert counts['coprime-divisor']==10
    # Mutations must be rejected (bad cap; nonprime; wrong exponent; invalid coprime divisor).
    R,m = 5,2
    a,p,e = rows[R,m]
    mutations = [(R,m,(a-1,p,e)),(R,m,(a,4,e)),(R,m,(a,p,e+1))]
    for (R0,m0),w in rows.items():
        if w[1]==0:
            mutations.append((R0,m0,(w[0],0,1)))
            break
    for R,m,w in mutations:
        try:
            check(R,m,w)
        except AssertionError:
            pass
        else:
            raise AssertionError(f'negative control wrongly accepted: {R,m,w}')
    print('PASS exact literal certificate:',len(rows), 'rows;',dict(counts),';',len(mutations),'negative controls rejected')

if __name__ == '__main__':
    main(sys.argv[1] if len(sys.argv)>1 else 'FiniteCases.lean')
