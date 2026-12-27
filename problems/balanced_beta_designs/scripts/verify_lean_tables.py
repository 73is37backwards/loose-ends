"""Recheck the literal Lean certificate tables using Python exact integers.

This does not replace the Lean proof or its kernel checks.
"""
from pathlib import Path
import ast, collections, math, re

p = Path(__file__).resolve().parent.parent / "lean"
s = (p / "FiniteCases.lean").read_text()
actual = {}
cnt = collections.Counter()

def prime(q):
    return q >= 2 and all(q % d for d in range(2, math.isqrt(q) + 1))

for R, start, table in re.findall(
    r"private def w_(\d+)_(\d+)\s*: List \(ℕ × ℕ × ℕ\) := (\[[^\n]*\])", s
):
    R, start = int(R), int(start)
    for i, (a, q, e) in enumerate(ast.literal_eval(table)):
        m = start + i + 2
        k = R * ((R + 1) * m + 2)
        M = k + a + 1
        assert (R, m) not in actual
        assert a >= (math.isqrt(16 * (R - 1) * k + 1) - 1) // 2
        F = sum(math.comb(k - 1, j) * math.comb(k + 1, j + 1) for j in range(R))
        if q == 0:
            assert e > 1 and F % e == 0 and math.gcd(e, math.factorial(M)) == 1
            cnt["coprime"] += 1
        else:
            assert prime(q) and F % q == 0
            if F % (q * q) == 0:
                cnt["square"] += 1
            else:
                assert q**e <= k and M < q ** (e + 1)
                cnt["skipped"] += 1
        actual[R, m] = (a, q, e)

expected = {
    (R, m)
    for R in range(5, 24)
    for m in range(2, 10000)
    if R * ((R + 1) * m + 2) < 10000
}
assert set(actual) == expected
print("Finite witness rows", len(actual), dict(cnt), "all exact, coverage complete")

s = (p / "Pell.lean").read_text()
w = ast.literal_eval(re.search(r"def rootWitnesses : List ℕ := (\[[\s\S]*?\])", s).group(1))
assert len(w) == 528
x, h = 1, 0
n_checked = 0
for n, b in enumerate(w):
    k = h + 2
    assert x * x == 3 * h * h + 1
    if k >= 30 and k % 2 == 0:
        rad = 4 * (3 * h + 1 + (x if n == 4 else -x)) + 1
        assert b * b < rad < (b + 1) ** 2
        n_checked += 1
    x, h = 2 * x + 3 * h, x + 2 * h
assert h + 2 >= 2**1000
print("Pell witness list", len(w), "nontrivial even checked", n_checked, "cutoff complete")

s = (p / "PrimeReciprocal.lean").read_text()
wheel = ast.literal_eval(re.search(r"private def wheel : List ℕ := (\[[^\n]*\])", s).group(1))
assert all(prime(q) for q in wheel)

def summ(a, n):
    return sum(
        (10**8 + i - 1) // i
        for i in range(a, a + n)
        if i >= 3 and all(i == q or i % q for q in wheel)
    )

blocks = re.findall(
    r"private theorem block_\d+_\d+ : blockNumerator (\d+) (\d+) = (\d+) := by decide", s
)
for a, n, b in blocks:
    assert summ(int(a), int(n)) == int(b)
assert len(blocks) == 50
prefixes = [(i, summ(0, i + 1)) for i in [5045, 6000, 25000]]
assert prefixes == [(5045, 190638782), (6000, 192598792), (25000, 209417219)]
print("Wheel", len(blocks), "blocks verified", prefixes)
