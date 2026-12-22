"""Independent finite test: construct terms by greedy complements, then compare formulas."""
from math import gcd


def formulas(p, q):
    h = p + q
    l = h + 1
    d = h // gcd(p, q)

    def c(n):
        return 2 if n % d == 0 else 3

    def a(n):
        return l * n + c(n)

    def b(j):
        u, r = divmod(j, h)
        return l * u + r + 1 + int(r + 1 >= c(u))

    return a, b, d, h


def greedy(p, q, count):
    selected = set()
    a = []
    for n in range(count):
        # If all subsequent a values are larger than the candidate, the
        # required summands are precisely in this trial complement.
        b = []
        j = 1
        limit = max(p, q) * n
        while len(b) <= limit:
            if j not in selected:
                b.append(j)
            j += 1
        value = b[p * n] + b[q * n]
        assert value > b[limit]
        assert not a or value > a[-1]
        a.append(value)
        selected.add(value)
    return a, [j for j in range(1, a[-1]) if j not in selected]


def main():
    pairs = a_terms = b_terms = 0
    for p in range(1, 21):
        for q in range(1, 21):
            if gcd(p, q) < 2:
                continue
            a, b, d, h = formulas(p, q)
            actual_a, actual_b = greedy(p, q, 120)
            assert all(a(i) == value for i, value in enumerate(actual_a))
            assert all(b(i) == value for i, value in enumerate(actual_b))
            assert all(a(i + d) - a(i) == (h + 1) * d for i in range(120))
            assert all(b(i + h * d) - b(i) == (h + 1) * d for i in range(1000))
            pairs += 1
            a_terms += len(actual_a)
            b_terms += len(actual_b)
    a, _, _, _ = formulas(3, 6)
    assert a(3) % 24 not in {a(i) % 24 for i in range(3)}
    _, b, _, _ = formulas(2, 4)
    assert b(19) + b(5) != b(18) + b(6)
    print(f"{pairs} parameter pairs; {a_terms} a-terms; {b_terms} b-terms; all checks passed.")


if __name__ == "__main__":
    main()
