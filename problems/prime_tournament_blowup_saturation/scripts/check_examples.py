"""Check the two examples in the paper.

Enumerate every way to add one vertex to the base tournament, and
test every vertex-deleted card for isomorphism. The Paley card has a
completion and the regular carousel has none. This is a finite check
of the examples, not part of the proof.
"""
from itertools import permutations
from math import comb


def cyclic_tournament(n, steps):
    return tuple(tuple((v - u) % n in steps for v in range(n)) for u in range(n))


def restrict(tournament, vertices):
    return tuple(tuple(tournament[u][v] for v in vertices) for u in vertices)


def card(tournament, vertex):
    return restrict(tournament, [u for u in range(len(tournament)) if u != vertex])


def score(tournament):
    return tuple(sorted(sum(row) for row in tournament))


def equivalent(a, b):
    if score(a) != score(b):
        return False
    n = len(a)
    for p in permutations(range(n)):
        if all(a[u][v] == b[p[u]][p[v]] for u in range(n) for v in range(u + 1, n)):
            return True
    return False


def is_prime(tournament):
    n = len(tournament)
    for mask in range(1, (1 << n) - 1):
        inside = [u for u in range(n) if (mask >> u) & 1]
        outside = [u for u in range(n) if not ((mask >> u) & 1)]
        if len(inside) > 1 and all(
            all(tournament[z][u] == tournament[z][inside[0]] for u in inside)
            for z in outside
        ):
            return False
    return True


def extensions(q):
    n = len(q)
    for mask in range(1 << n):
        out = tuple(bool((mask >> u) & 1) for u in range(n))
        r = tuple(q[u] + (not out[u],) for u in range(n)) + (out + (False,),)
        if all(equivalent(q, card(r, v)) for v in range(n + 1)):
            yield mask, r


def main():
    paley = cyclic_tournament(7, {1, 2, 4})
    base = card(paley, 0)
    if not is_prime(base) or not list(extensions(base)):
        raise AssertionError("the Paley card should be prime and have a completion")
    print(f"Paley card: completed; eventual arc count for s=2 is {2**2 * comb(7, 2)}.")

    carousel = cyclic_tournament(5, {1, 2})
    if not is_prime(carousel) or list(extensions(carousel)):
        raise AssertionError("the regular carousel should be prime and have no completion")
    print("Five-vertex carousel: no completion; linear regime.")
    triangle = cyclic_tournament(3, {1})
    if not is_prime(triangle) or list(extensions(triangle)):
        raise AssertionError("the directed triangle should be prime without a completion")
    print("Directed triangle: no completion; linear regime even at q=3.")

    # A completion need not survive changing an arc while keeping a tournament.
    a = [list(row) for row in paley]
    a[0][1], a[1][0] = a[1][0], a[0][1]
    if all(equivalent(base, card(a, v)) for v in range(len(a))):
        raise AssertionError("single-arc reversal should fail the card checks")
    print("Negative control: reversing one arc of the Paley tournament is rejected.")


if __name__ == "__main__":
    main()
