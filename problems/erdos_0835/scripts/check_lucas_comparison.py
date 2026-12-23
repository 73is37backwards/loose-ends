"""Compare the 21 December 2026 Lucas census to the 6 December condition.

Source: https://isitsolved.com/journal/2612.01729
Source code snapshot: Ethan-prog-netizen/erdos-835-287-progress@e85c85bb.
Run with Python 3 and assertions enabled; no dependencies beyond the earlier
repository check_symmetry.py. This tests the same finite domain, not all
possible automorphisms or the coloring conjecture itself.
"""
from collections import Counter
from math import comb
from check_symmetry import admissible, is_prime, lam


def count_invariant_supersets(k, q, cycles, fixed, used_cycles, used_fixed):
    remaining = k - q * used_cycles - used_fixed
    return sum(comb(cycles - used_cycles, j) *
               comb(fixed - used_fixed, remaining - q * j)
               for j in range(cycles - used_cycles + 1)
               if 0 <= remaining - q * j <= fixed - used_fixed)


def modular_obstruction(k, q, cycles, fixed, fixed_colors):
    for i in range(cycles + 1):
        for j in range(fixed + 1):
            size = q * i + j
            if size >= k:
                continue
            inv = count_invariant_supersets(k, q, cycles, fixed, i, j)
            count = lam(k, size)
            if inv < fixed_colors * (count % q) or (inv - fixed_colors * count) % q:
                return True
    return False


def census():
    counts = Counter()
    for p in range(17, 252):
        if not is_prime(p):
            continue
        k = p - 1
        for q in range(3, p):
            if not is_prime(q):
                continue
            for cycles in range(1, 2 * k // q + 1):
                fixed = 2 * k - cycles * q
                choices = [j for j in range(cycles + 1)
                           if 0 <= k - 1 - q * j <= fixed]
                if len(choices) != 1:
                    continue
                color_cycles = cycles - choices[0]
                if not 1 <= color_cycles <= p // q:
                    continue
                fixed_colors = p - q * color_cycles
                r = k - (cycles // 2) * q
                slice_excluded = (cycles % 2 == 0 and r >= 3 and
                                  (r % 2 == 1 or not is_prime(r + 1) or r <= 15))
                later_excluded = modular_obstruction(k, q, cycles, fixed, fixed_colors)
                prior_excluded = not admissible(k, q, cycles, fixed, color_cycles, fixed_colors)
                assert not later_excluded or prior_excluded
                counts['domain'] += 1
                counts['slice_excluded'] += slice_excluded
                counts['later_excluded'] += later_excluded
                counts['later_beyond_slice'] += later_excluded and not slice_excluded
                counts['prior_excluded'] += prior_excluded
    expected = dict(domain=1368, slice_excluded=1094, later_excluded=1135,
                    later_beyond_slice=85, prior_excluded=1135)
    assert counts == expected, counts
    print(dict(counts))
    print('Every later modular exclusion is already excluded by the earlier sieve.')


if __name__ == '__main__':
    census()
