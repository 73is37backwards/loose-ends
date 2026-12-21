"""Reproduce the small-order checks for unique diamond saturation.

A diamond is counted by its five-edge subset, not by an embedding.
The exhaustive check is independent of the weighted identity in the paper.
"""
from argparse import ArgumentParser
from itertools import combinations


def ground(n):
    edges = list(combinations(range(n), 2))
    index = {edge: 1 << i for i, edge in enumerate(edges)}
    diamonds = []
    for vertices in combinations(range(n), 4):
        complete = sum(index[e] for e in combinations(vertices, 2))
        diamonds.extend(complete ^ index[e] for e in combinations(vertices, 2))
    return edges, index, diamonds


def graph_mask(edges, index):
    return sum(index[tuple(sorted(edge))] for edge in edges)


def is_unique(mask, full, count):
    if count(mask):
        return False
    missing = full ^ mask
    while missing:
        edge = missing & -missing
        if count(mask | edge) != 1:
            return False
        missing ^= edge
    return True


def graph_data(n, mask, index):
    neighbors = [set() for _ in range(n)]
    for (u, v), edge in index.items():
        if mask & edge:
            neighbors[u].add(v)
            neighbors[v].add(u)
    return neighbors


def classify(neighbors):
    n = len(neighbors)
    degrees = [len(row) for row in neighbors]
    paw = n == 4 and sorted(degrees) == [1, 2, 2, 3]
    srg = all(d == degrees[0] for d in degrees) and all(
        len(neighbors[u] & neighbors[v]) == (0 if v in neighbors[u] else 2)
        for u, v in combinations(range(n), 2)
    )
    return paw, srg


def weighted_identity(neighbors):
    n = len(neighbors)
    marked = [
        [int(v in neighbors[u] and bool(neighbors[u] & neighbors[v])) for v in range(n)]
        for u in range(n)
    ]
    x = [
        [int(u == v) + int(v in neighbors[u]) + marked[u][v] for v in range(n)]
        for u in range(n)
    ]
    for u in range(n):
        for v in range(n):
            in_triangle_block = marked[u][v] if u != v else any(marked[u])
            target = 2 + 6 * in_triangle_block + (len(neighbors[u]) - 1 if u == v else 0)
            if sum(x[u][w] * x[w][v] for w in range(n)) != target:
                raise AssertionError(f"weighted identity fails at {u=}, {v=}")


def exhaustive(n):
    edges, index, diamonds = ground(n)
    size = 1 << len(edges)
    # Subset zeta transform: after processing all bits, the value at a
    # graph mask counts the five-edge diamond masks contained in it.
    counts = bytearray(size)
    for diamond in diamonds:
        counts[diamond] += 1
    for bit in (1 << i for i in range(len(edges))):
        for start in range(0, size, 2 * bit):
            for i in range(start, start + bit):
                counts[i + bit] += counts[i]
    paws = srgs = 0
    for mask, count in enumerate(counts):
        if count == 0:
            unique = is_unique(mask, size - 1, counts.__getitem__)
            # Potential right-hand-side witnesses are sparse; comparing
            # every diamond-free graph also tests the converse.
            neighbors = graph_data(n, mask, index)
            paw, srg = classify(neighbors)
            if unique != (paw or srg):
                raise AssertionError(f"classification fails at {n=}, {mask=}")
            if unique:
                weighted_identity(neighbors)
                paws += paw
                srgs += srg
    expected = (12, 3) if n == 4 else (0, 0)
    if (paws, srgs) != expected:
        raise AssertionError(f"unexpected witness counts at {n=}")
    return size, paws, srgs


def check_folded_cube():
    # The folded 5-cube: even subsets of [5], with adjacency when
    # the symmetric difference has four elements.
    vertices = [x for x in range(32) if x.bit_count() % 2 == 0]
    n = len(vertices)
    edges, index, diamonds = ground(n)
    mask = graph_mask(
        [(u, v) for u, v in edges if (vertices[u] ^ vertices[v]).bit_count() == 4], index
    )
    count = lambda graph: sum((graph & d) == d for d in diamonds)
    neighbors = graph_data(n, mask, index)
    if not is_unique(mask, (1 << len(edges)) - 1, count) or classify(neighbors) != (False, True):
        raise AssertionError("the folded cube should be a nontrivial example")
    weighted_identity(neighbors)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--max-order", type=int, choices=range(4, 8), default=7)
    args = parser.parse_args()
    edges, index, diamonds = ground(4)
    if len(set(diamonds)) != 6:
        raise AssertionError("the complete graph K4 contains six diamond subgraphs")
    paw = graph_mask([(0, 1), (0, 2), (1, 2), (0, 3)], index)
    count = lambda graph: sum((graph & d) == d for d in diamonds)
    full = (1 << len(edges)) - 1
    if not is_unique(paw, full, count):
        raise AssertionError("positive paw control failed")
    if is_unique(paw ^ index[(0, 3)], full, count):
        raise AssertionError("deleting the pendant edge should fail unique saturation")
    check_folded_cube()
    print("The folded 5-cube checks as a (16,5,0,2) SRG.")
    for n in range(4, args.max_order + 1):
        checked, paws, srgs = exhaustive(n)
        print(f"n={n}: {checked:,} labelled graphs; {paws} paws, {srgs} SRGs.")


if __name__ == "__main__":
    main()
