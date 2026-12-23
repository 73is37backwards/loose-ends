#!/usr/bin/env python3
"""Exact checks of the two counterexamples (standard library only, a few seconds).

Expected last line: all checks passed
"""
import random
from fractions import Fraction as Q
from math import floor

random.seed(7)
PLACES = 12


def floor_op(x, y):
    """Theorem 2: add the integer parts and average the fractional parts."""
    return floor(x) + floor(y) + Q(1, 2) * (x - floor(x) + y - floor(y))


def digits(x, b):
    out = []
    for _ in range(PLACES):
        x *= b
        out.append(floor(x))
        x -= out[-1]
    assert x == 0
    return out


def read(ds, b):
    return sum(Q(d, b ** (j + 1)) for j, d in enumerate(ds))


def digit_sum(u, v):
    """Theorem 3: the operation on [1, oo), with neutral element 1."""
    if u == 1:
        return v
    if v == 1:
        return u
    n, m = floor(u), floor(v)
    return n + m + read([a + b for a, b in zip(digits(u - n, n + 1), digits(v - m, m + 1))], n + m + 1)


def digit_op(x, y):
    """The operation on the line; the fractional part t corresponds to 1/(1-t)."""
    w = digit_sum(1 / (1 - (x - floor(x))), 1 / (1 - (y - floor(y))))
    return floor(x) + floor(y) + 1 - 1 / w


def random_real():
    return Q(random.randint(-60, 60), random.randint(1, 12))


def random_half_line():
    if random.random() < 0.1:
        return Q(1)
    n = random.randint(1, 4)
    return n + read([random.randint(0, n) for _ in range(PLACES)], n + 1)


def random_line():
    return random.randint(-3, 3) + 1 - 1 / random_half_line()


def test(F, sample, trials, associative):
    for _ in range(trials):
        x, y, u, v = (sample() for _ in range(4))
        if F(x, y) != F(y, x) or F(F(x, y), F(u, v)) != F(F(x, u), F(y, v)):
            return False
        if x < y and not F(x, u) < F(y, u):
            return False
        if associative and F(F(x, y), u) != F(x, F(y, u)):
            return False
    return True


assert test(floor_op, random_real, 40000, False)
assert all((floor_op(x, x) == x) == (0 <= x < 1) for x in (Q(a, 24) for a in range(-120, 121)))
eps = Q(1, 10**9)
assert floor_op(1 - eps, Q(1, 2)) < Q(3, 4) and floor_op(Q(1), Q(1, 2)) == Q(5, 4)
print("floor operation: identities, order, reflexive points and jump at 1")

assert test(digit_op, random_line, 10000, True)
assert all((digit_op(x, x) == x) == (x == 0) for x in (random_line() for _ in range(5000)))
print("digit operation: identities, order and reflexive point")

# Jumps of u -> u + v at every terminating expansion with n = 1, 2 and up to four digits.
v = Q(5, 4)
for n in (1, 2):
    for a in range(1, (n + 1) ** 4):
        u = n + Q(a, (n + 1) ** 4)
        below = u - Q(1, (n + 1) ** PLACES)
        assert digit_sum(u, v) - digit_sum(below, v) > Q(1, (n + 2) ** 5)
print("digit operation: jumps at terminating expansions")

# Control: averaging the fractional parts instead of adding digits breaks the identities.
def wrong_sum(u, v):
    if u == 1 or v == 1:
        return u * v
    return floor_op(u, v)


assert not test(wrong_sum, random_half_line, 2000, True)
print("control: averaging instead of adding digits is rejected")
print("all checks passed")
