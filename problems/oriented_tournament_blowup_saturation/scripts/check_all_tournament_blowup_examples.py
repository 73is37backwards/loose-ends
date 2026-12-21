#!/usr/bin/env python3
"""Finite checks for the saturation of balanced tournament blow-ups plus an arc.

The checker never assumes the structural classification when enumerating
small hosts. Copies are injective arc-preserving maps, not induced copies.
Saturation tests both orientations of every nonadjacent pair.
These computations illustrate the proof; they do not prove the theorem.
"""

from collections import Counter
from itertools import combinations, permutations, product


def require(condition, message):
    if not condition:
        raise AssertionError(message)


def cyclic_triangle():
    return tuple(tuple((v - u) % 3 == 1 for v in range(3)) for u in range(3))


def transitive(n):
    return tuple(tuple(u < v for v in range(n)) for u in range(n))


def lexicographic_product(outer, inner):
    q, s = len(outer), len(inner)
    return tuple(
        tuple(
            inner[x % s][y % s] if x // s == y // s else outer[x // s][y // s]
            for y in range(q * s)
        ) for x in range(q * s)
    )


def independent_blowup(base, s, isolates=0):
    active = len(base) * s
    return tuple(
        tuple(
            u < active and v < active and base[u // s][v // s]
            for v in range(active + isolates)
        ) for u in range(active + isolates)
    )


def card(tournament, dropped):
    remaining = [v for v in range(len(tournament)) if v != dropped]
    return tuple(tuple(tournament[u][v] for v in remaining) for u in remaining)


def equivalent(a, b):
    if len(a) != len(b):
        return False
    n = len(a)
    out_a, out_b = [sum(row) for row in a], [sum(row) for row in b]
    if sorted(out_a) != sorted(out_b):
        return False
    groups = sorted(set(out_a))
    src = [[i for i in range(n) if out_a[i] == d] for d in groups]
    dst = [[i for i in range(n) if out_b[i] == d] for d in groups]
    for imgs in product(*(permutations(block) for block in dst)):
        image = [-1] * n
        for indices, values in zip(src, imgs):
            for i, v in zip(indices, values):
                image[i] = v
        if all(a[u][v] == b[image[u]][image[v]] for u, v in combinations(range(n), 2)):
            return True
    return False


def has_common_card(parent, base):
    return all(equivalent(base, card(parent, v)) for v in range(len(parent)))


def twin_pairs(parent):
    n = len(parent)
    return tuple(
        (x, y) for x, y in combinations(range(n), 2)
        if all(parent[z][x] == parent[z][y] for z in range(n) if z != x and z != y)
    )


def homogeneous_extensions(base):
    """Test all 2^q extensions of a fixed labeled card on a new vertex."""
    n = len(base)
    for incoming in product((False, True), repeat=n):
        parent = tuple(base[u] + (incoming[u],) for u in range(n)) + (
            tuple(not x for x in incoming) + (False,),
        )
        if has_common_card(parent, base):
            yield parent


def literal_patterns(total):
    """Bitmasks of all literal embeddings of T2[2] disjoint union one arc."""
    pairs = list(combinations(range(total), 2))
    bit = {(u, v): 1 << (2 * i + d)
           for i, (a, b) in enumerate(pairs)
           for d, (u, v) in enumerate(((a, b), (b, a)))}
    required = ((0, 2), (0, 3), (1, 2), (1, 3), (4, 5))
    masks = {
        sum(bit[image[u], image[v]] for u, v in required)
        for image in permutations(range(total), 6)
    }
    return bit, masks


def enumerate_q2_s2(active):
    """Exhaust all labeled oriented cores with exactly this many active vertices."""
    total = active + 2
    bit, patterns = literal_patterns(total)
    active_pairs = tuple(combinations(range(active), 2))
    both = [(bit[u, v], bit[v, u]) for u, v in active_pairs]
    active_mask = sum(a + b for a, b in both)
    inc = [sum(b for (u, v), b in bit.items()
               if u < active and v < active and x in (u, v))
           for x in range(active)]
    old = tuple(sorted(p for p in patterns if p & active_mask == p))
    after = {
        add: tuple(sorted(p ^ add for p in patterns
                          if p & add and (p ^ add) & active_mask == p ^ add))
        for add in bit.values()
    }
    # Prune when even the as-yet unconstrained old arcs cannot satisfy a
    # necessary insertion test. Each gate is derived from literal embeddings,
    # not from a theorem about the shape of the active core.
    gates = [after[bit[active, active + 1]]] + [after[bit[v, active]] for v in range(active)]
    alive0 = tuple((1 << len(candidates)) - 1 for candidates in gates)
    choices = [(0, a, b) for a, b in both]
    allowed = [
        tuple(
            tuple(
                sum(1 << i for i, p in enumerate(gate) if not (p & ((a | b) ^ state)))
                for gate in gates
            ) for state in states
        ) for (a, b), states in zip(both, choices)
    ]
    n_pair = len(choices)
    full_space = 3 ** n_pair
    pruned_weight = [3 ** (n_pair - i - 1) for i in range(n_pair)]
    visited = 0
    saturated = []

    def search(depth, selected, alive):
        nonlocal visited
        if depth == n_pair:
            visited += 1
            if any(not selected & mask for mask in inc):
                return
            if any(selected & p == p for p in old):
                return
            for u, v in combinations(range(total), 2):
                a, b = bit[u, v], bit[v, u]
                if not selected & (a | b):
                    if any(not any(selected & p == p for p in after[add]) for add in (a, b)):
                        return
            saturated.append(selected)
            return
        for index, state in enumerate(choices[depth]):
            keep = tuple(x & y for x, y in zip(alive, allowed[depth][index]))
            if all(keep):
                search(depth + 1, selected | state, keep)
            else:
                visited += pruned_weight[depth]

    search(0, 0, alive0)
    require(visited == full_space, "incomplete ternary assignment coverage")
    return saturated, bit, full_space


def all_labelings(core, bit):
    """Every labeled arc mask isomorphic to the given small core."""
    n = len(core)
    arcs = tuple((u, v) for u in range(n) for v in range(n) if core[u][v])
    return {sum(bit[f[u], f[v]] for u, v in arcs) for f in permutations(range(n))}


def contains_q2_pattern(out, s):
    """Direct search for disjoint sources S, targets T, and an extra arc."""
    n = len(out)
    all_vertices = (1 << n) - 1
    for sources in combinations(range(n), s):
        source_mask = sum(1 << v for v in sources)
        bound = all_vertices ^ source_mask
        for v in sources:
            bound &= out[v]
        if bound.bit_count() < s:
            continue
        targets = tuple(v for v in range(n) if bound >> v & 1)
        for sinks in combinations(targets, s):
            remaining = all_vertices ^ (source_mask | sum(1 << v for v in sinks))
            if any(out[v] & remaining for v in range(n) if remaining >> v & 1):
                return True
    return False


def verify_exception(s):
    host = independent_blowup(cyclic_triangle(), s, 2)
    n = len(host)
    out = [sum(1 << v for v in range(n) if host[u][v]) for u in range(n)]
    require(not contains_q2_pattern(out, s), "cyclic exceptional core already has the pattern")
    count = 0
    for u, v in combinations(range(n), 2):
        if not host[u][v] and not host[v][u]:
            for a, b in ((u, v), (v, u)):
                out[a] ^= 1 << b
                require(contains_q2_pattern(out, s), "cyclic exceptional core is not saturated")
                out[a] ^= 1 << b
                count += 1
    return count


def split_twin_witness(parent, a, b, s):
    """Produce and check a literal F+e embedding in a mutant host."""
    labels = [u for u in range(len(parent)) if u != b]
    base = card(parent, b)
    host = independent_blowup(parent, s)
    # Represent base classes by lists; the class at a is split across a,b.
    parts = [[u * s + t for t in range(s)] for u in labels]
    i = labels.index(a)
    parts[i][-1] = b * s
    separate = (a * s + s - 1, b * s + 1)
    if not host[separate[0]][separate[1]]:
        separate = separate[::-1]
    image = [x for part in parts for x in part] + list(separate)
    require(len(image) == len(set(image)), "mutant witness is not injective")
    require(host[separate[0]][separate[1]], "mutant witness lacks the isolated-pattern arc")
    require(all(
        host[x][y] for j in range(len(base)) for k in range(len(base)) if base[j][k]
        for x in parts[j] for y in parts[k]
    ), "mutant witness lacks a required blow-up arc")


def check_cards_and_twins():
    cycle = cyclic_triangle()
    positive = lexicographic_product(cycle, cycle)
    negative = lexicographic_product(cycle, transitive(2))
    for name, parent, expected in (("C3 o C3", positive, ()),
                                   ("C3 o T2", negative, ((0, 1), (2, 3), (4, 5)))):
        base = card(parent, 0)
        require(has_common_card(parent, base), f"{name} does not have homogeneous cards")
        twins = twin_pairs(parent)
        require(twins == expected, f"{name} has unexpected twins")
        extensions = list(homogeneous_extensions(base))
        clean = sum(not twin_pairs(extension) for extension in extensions)
        require((clean > 0) == (parent == positive), "wrong twin-free completion status")
        print(f"{name}: {len(parent)} common cards; twins {list(twins)}; "
              f"labeled completions {len(extensions)}, twin-free {clean}.")
    # Negative control: the faulty model equates homogeneous cards with an
    # admissible blow-up core, ignoring twin-freeness.
    mutant_accepts = has_common_card(negative, card(negative, 1))
    require(mutant_accepts, "the negative control did not exercise the mutant")
    require(bool(twin_pairs(negative)), "the negative control needs a twin pair")
    split_twin_witness(negative, 0, 1, 2)
    print("Mutant rejected: homogeneous cards alone admit a core already containing F+e.")


def main():
    for active, expected_arcs, reference in (
        (5, 10, transitive(5)), (6, 12, independent_blowup(cyclic_triangle(), 2))
    ):
        accepted, bits, total = enumerate_q2_s2(active)
        require(bool(accepted), "an expected core was not found")
        counts = Counter(mask.bit_count() for mask in accepted)
        require(set(counts) == {expected_arcs}, "unexpected arc count")
        require(set(accepted) == all_labelings(reference, bits),
                "the saturated masks are not exactly all labelings of the expected core")
        print(f"T2[2]+e, 2 isolates, {active} active: {total} labeled assignments; "
              f"{len(accepted)} saturated cores; arc histogram {dict(sorted(counts.items()))}.")
    for s in (2, 3, 4, 5):
        additions = verify_exception(s)
        print(f"C3[{s}] + 2 isolates: F+e-free; all {additions} oriented arc additions succeed.")
    check_cards_and_twins()
    require(not list(homogeneous_extensions(cyclic_triangle())),
            "a 4-vertex tournament unexpectedly has only cyclic triangle cards")
    print("C3 as a base: zero homogeneous completions on four vertices.")


if __name__ == "__main__":
    main()
