"""Independent finite checks of the interval lemma and the scale inequalities.

Run with Python 3. No finite computation substitutes for the universal Lean proof.
"""
from math import isqrt
from random import Random


def main():
    limit = 200_000
    squarefree = bytearray(b"\x01") * (limit + 1)
    squarefree[0] = 0
    for d in range(2, isqrt(limit) + 1):
        q = d * d
        squarefree[q : limit + 1 : q] = b"\x00" * (limit // q)
    prefix = [0] * (limit + 1)
    for n in range(1, limit + 1):
        prefix[n] = prefix[n - 1] + int(n % 2 == 1 and squarefree[n])

    rng = Random(30)
    checks = 0
    for D in range(16, 149):
        end = min(limit, D**3 // 16)
        for h in sorted({16 * D, 16 * D + 1, 17 * D, min(end, 32 * D)}):
            if h > end:
                continue
            starts = {
                0, end - h, max(0, end - h - 1),
                *(rng.randrange(end - h + 1) for _ in range(100)),
            }
            for x in starts:
                assert 16 * (x + h) <= D**3 and 16 * D <= h
                assert prefix[x + h] - prefix[x] > 0, (x, h, D)
                checks += 1

    scales = 0
    for p in range(1, 151):
        base = 2**20 * p * p
        for n in {
            base, base + 1, base + 16 * p - 1,
            *(base + rng.randrange(1, 10**9) for _ in range(100)),
        }:
            x, h, D = n * n // p, n // p, n // (16 * p)
            assert D >= 2 and 16 * (x + h) <= D**3 and 16 * D <= h
            assert n * n < p * (x + 1) <= p * (x + h) < (n + 1)**2
            scales += 1

    for j in range(40, 10_001):
        assert 20 + 2 * (2**j - 1) <= 4 * 2**j
        assert 2 * (j + 2**32 + 1) <= 2**j

    # Negative control: a nonempty interval alone need not contain an odd
    # squarefree integer. In (8, 9], the sole integer is not squarefree.
    assert prefix[9] - prefix[8] == 0
    print(f"{checks} interval checks, {scales} scale checks, "
          "9961 symbolic exponent checks; negative control passed")


if __name__ == "__main__":
    main()
