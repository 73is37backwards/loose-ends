"""Audit the finite half-gap quadrilateral certificates using Python 3.

No dependencies. For the five cases this independently verifies the proper
colouring count, computes rotational reconfiguration components, and
checks the smallest maximum frozen-core size. Finally it deliberately
keeps only one orientation of the octagonal pattern and checks that this
incorrect model does have an invariant component and an empty core.
Bits of a mask are vertices with colour one, numbered from the least bit.
"""
from collections import Counter
from itertools import permutations


PATTERNS = [
    (8, (1, 1, 2), 24, 38, 38, 8),
    (14, (1, 2, 4), 84, 156, 114, 12),
    (16, (1, 2, 5), 96, 358, 230, 12),
    (24, (1, 2, 9), 144, 5948, 3380, 20),
    (24, (2, 3, 7), 144, 8092, 3460, 12),
]


def edges_for(q, orders):
    """The antipodal half-gap comes last."""
    orders = tuple(orders)
    return sorted({
        (1 << x) | (1 << ((x + a) % q)) |
        (1 << ((x + a + b) % q)) | (1 << ((x + q // 2) % q))
        for x in range(q) for a, b, _ in orders
    })


def legal_words(q, edges):
    """Assign one vertex at a time; reject only at a completed monochromatic edge."""
    by_last = [[] for _ in range(q)]
    for edge in edges:
        by_last[edge.bit_length() - 1].append(edge)

    def visit(i, word):
        if i == q:
            yield word
            return
        for child in (word, word | (1 << i)):
            if all(0 < (child & edge) < edge for edge in by_last[i]):
                yield from visit(i + 1, child)

    return set(visit(0, 0))


def analyze(q, edges):
    words = legal_words(q, edges)
    full = (1 << q) - 1
    incident = [
        [edge ^ (1 << i) for edge in edges if edge & (1 << i)]
        for i in range(q)
    ]
    hist = Counter()
    for word in words:
        core = full
        while True:
            nxt = core
            for i, witnesses in enumerate(incident):
                bit = 1 << i
                opposite = core & ((full ^ word) if word & bit else word)
                if core & bit and not any((edge & opposite) == edge for edge in witnesses):
                    nxt ^= bit
            if nxt == core:
                hist[core.bit_count()] += 1
                break
            core = nxt

    unvisited = set(words)
    components = fixed = 0
    while unvisited:
        word = unvisited.pop()
        component = [word]
        for x in component:
            for i in range(q):
                y = x ^ (1 << i)
                if y in unvisited:
                    unvisited.remove(y)
                    component.append(y)
        components += 1
        rotated = (word >> 1) | ((word & 1) << (q - 1))
        fixed += rotated in component

    return len(words), components, fixed, min(hist), sorted(hist.items())


def main():
    for q, gaps, count, proper, comps, minimum in PATTERNS:
        edges = edges_for(q, permutations(gaps))
        words, nc, nf, size, hist = analyze(q, edges)
        assert (len(edges), words, nc, nf, size) == (count, proper, comps, 0, minimum)
        print(f"{q:2d} {gaps}: edges={len(edges)} proper={words} components={nc} "
              f"rotation-invariant={nf} min-core={size}; histogram={hist}")

    wrong = edges_for(8, [(1, 1, 2)])
    _, _, nf, size, _ = analyze(8, wrong)
    assert nf > 0 and size == 0
    print("Negative control: one orientation only fails (invariant component, empty core).")


if __name__ == "__main__":
    main()

