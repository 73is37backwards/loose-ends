#!/usr/bin/env python3
"""Replay the quadratic explicit extension algorithm for cyclic 4-polytopes.

This is a Python prototype of the word-RAM algorithm, not a proof of Python
running time. Input to extend4 is n ranks and an iterable of generating faces
of a promised geometric complex on the moment curve. Ranks start at 0.
Run this file without arguments to execute the independent replay checks.
"""

from itertools import combinations
from operator import itemgetter
from random import Random


class CalendarTopology:
    """Shared aligned blocks, plus integer lookups for the calendar."""
    def __init__(self, n, forced_leaf_bits=None):
        self.n = n
        k = (n - 1).bit_length()
        self.universe = universe = 1 << k
        h = max(1, k // 2).bit_length() - 1
        if forced_leaf_bits is not None:
            h = min(k, forced_leaf_bits)
        self.bits = bits = [h]
        while bits[-1] < k:
            previous = bits[-1]
            bits.append(min(k, max(previous + 1, 3 * previous // 2)))
        self.sizes = tuple(1 << x for x in bits)
        self.msb = msb = [-1] * (2 * universe)
        self.lsb = lsb = [-1] * (2 * universe)
        for i in range(1, 2 * universe):
            msb[i] = 1 + msb[i >> 1]
            lsb[i] = 0 if i & 1 else 1 + lsb[i >> 1]
        self.level = level = [0] * k
        s = 0
        for bit in range(k):
            while bits[s] <= bit:
                s += 1
            level[bit] = s

    def ancestor(self, a, b):
        """Least level containing both, for a != b."""
        return self.level[self.msb[a ^ b]]


class Calendar:
    """As the clock advances, return the least ever inserted key > clock."""
    def __init__(self, top):
        self.top = top
        self.leaf = [0] * (top.universe // top.sizes[0])
        self.first = [None] + [
            [-1] * (top.universe // size) for size in top.sizes[1:]
        ]
        self.cache = [top.n] * len(top.sizes)
        self.x = self.nonempty = 0

    def set_cache(self, level, key):
        self.cache[level] = key
        if key < self.top.n:
            self.nonempty |= 1 << level
        else:
            self.nonempty &= ~(1 << level)

    def future(self, level, active_child):
        top = self.top
        child_level = level - 1
        end = ((self.x >> top.bits[level]) + 1) * (
            top.sizes[level] // top.sizes[child_level]
        )
        for node in range(active_child + 1, end):
            if child_level == 0:
                if not self.leaf[node]:
                    continue
            elif self.first[child_level][node] == -1:
                continue
            desc = child_level
            while desc:
                node = self.first[desc][node]
                desc -= 1
            return node * top.sizes[0] + top.lsb[self.leaf[node]]
        return top.n

    def insert(self, key):
        top = self.top
        if not self.x < key < top.n:
            raise ValueError("calendar key must be strictly after the clock")
        node = key >> top.bits[0]
        prior = self.leaf[node]
        bit = 1 << (key & (top.sizes[0] - 1))
        if prior & bit:
            return
        self.leaf[node] |= bit
        if not prior:
            for level in range(1, len(top.bits)):
                parent = key >> top.bits[level]
                child = key >> top.bits[level - 1]
                earliest = self.first[level][parent]
                if earliest == -1 or child < earliest:
                    self.first[level][parent] = child
                if earliest != -1:
                    break
        level = top.ancestor(self.x, key)
        if level and key < self.cache[level]:
            self.set_cache(level, key)

    def tick(self, x):
        top = self.top
        if x != self.x + 1 or x >= top.n:
            raise ValueError("calendar tick must be one step")
        level = top.ancestor(self.x, x)
        self.x = x
        for s in range(1, level):
            self.set_cache(s, self.future(s, x >> top.bits[s - 1]))
        if level:
            active = x >> top.bits[level - 1]
            value = self.cache[level]
            if value < top.n and value >> top.bits[level - 1] == active:
                self.set_cache(level, self.future(level, active))

    def minimum(self):
        top = self.top
        width = top.sizes[0]
        node = self.x >> top.bits[0]
        active = self.leaf[node] & (-1 << ((self.x & (width - 1)) + 1))
        if active:
            return node * width + top.lsb[active]
        if self.nonempty:
            return self.cache[top.lsb[self.nonempty]]
        return top.n


class RMQFactory:
    """Static RMQ in linear build time, then constant-time queries."""
    def __init__(self, n):
        self.n = n
        self.euler_len = m = 2 * n - 1
        self.block_len = b = max(1, (m.bit_length() - 1) // 2)
        self.logs = logs = [-1] * (m + 1)
        for i in range(1, m + 1):
            logs[i] = 1 + logs[i >> 1]
        self.micro = out = []
        for shape in range(1 << (b - 1)):
            depth = [0] * b
            for i in range(1, b):
                depth[i] = depth[i - 1] + (1 if shape >> (i - 1) & 1 else -1)
            table = [0] * (b * b)
            for i in range(b):
                best = i
                for j in range(i, b):
                    if depth[j] < depth[best]:
                        best = j
                    table[i * b + j] = best
            out.append(table)

    def build(self, values):
        n = self.n
        left = [-1] * n
        right = [-1] * n
        path = []
        for i in range(n):
            last = -1
            while path and values[path[-1]] > values[i]:
                last = path.pop()
            if path:
                right[path[-1]] = i
            if last >= 0:
                left[i] = last
            path.append(i)
        depth, vertex = [], []
        first = [-1] * n
        # A returning visit appends the parent, but need not record first.
        walk = [(path[0], 0, False)]
        while walk:
            node, d, returning = walk.pop()
            if not returning:
                first[node] = len(depth)
                if right[node] != -1:
                    walk.extend(((node, d, True), (right[node], d + 1, False)))
                if left[node] != -1:
                    walk.extend(((node, d, True), (left[node], d + 1, False)))
            vertex.append(node)
            depth.append(d)
        if len(depth) != self.euler_len:
            raise AssertionError("incorrect Euler tour")
        b = self.block_len
        num_blocks = (len(depth) + b - 1) // b

        def shallower(i, j):
            return i if depth[i] <= depth[j] else j

        types, bests = [], []
        for p in range(num_blocks):
            start = p * b
            best, shape = start, 0
            for i in range(start + 1, min(start + b, len(depth))):
                if depth[i] > depth[i - 1]:
                    shape |= 1 << (i - start - 1)
                best = shallower(best, i)
            types.append(shape)
            bests.append(best)
        sparse = [bests]
        width = 2
        while width <= num_blocks:
            old = sparse[-1]
            sparse.append([
                shallower(old[i], old[i + width // 2])
                for i in range(num_blocks - width + 1)
            ])
            width *= 2

        def inside(block, lo, hi):
            return block * b + self.micro[types[block]][lo * b + hi]

        def rmq(i, j):
            left_visit, right_visit = first[i], first[j]
            if left_visit > right_visit:
                left_visit, right_visit = right_visit, left_visit
            p, lo = divmod(left_visit, b)
            q, hi = divmod(right_visit, b)
            if p == q:
                return vertex[inside(p, lo, hi)]
            best = shallower(inside(p, lo, b - 1), inside(q, 0, hi))
            if p + 1 < q:
                level = self.logs[q - p - 1]
                row = sparse[level]
                best = shallower(best, shallower(row[p + 1], row[q - (1 << level)]))
            return vertex[best]

        return rmq


def backward_thresholds(n, mandatory):
    """M[y][z] is the largest later first index blocking (x,y,z)."""
    last = [[-1] * n for _ in range(n)]
    for a, b, c in mandatory:
        last[a][b] = max(last[a][b], c)
    middle = [[-1] * n for _ in range(n)]
    for a, row in enumerate(last):
        stack = []
        for z in range(1, n):
            b = z - 1
            if row[b] > z:
                stack.append(b)
            while stack and row[stack[-1]] <= z:
                stack.pop()
            if stack:
                middle[a][z] = stack[-1]
    result = [[-1] * n for _ in range(n)]
    for z in range(n):
        stack = []
        for y in range(1, n):
            a = y - 1
            if middle[a][z] > y:
                stack.append(a)
            while stack and middle[stack[-1]][z] <= y:
                stack.pop()
            if stack:
                result[y][z] = stack[-1]
    return result


def complete_triangles(n, mandatory):
    """Complete an input triangle family to an exact 2-skeleton."""
    later = backward_thresholds(n, mandatory)
    factory = RMQFactory(n)
    minima = [factory.build(row) for row in later]
    top = CalendarTopology(n)
    calendars = [Calendar(top) for _ in range(n)]
    chosen = []
    for x in range(n):
        if x:
            for calendar in calendars:
                calendar.tick(x)
        minimum = [calendar.minimum() for calendar in calendars]
        stack = []
        limit = [n - 1] * n
        for y in range(n - 1, -1, -1):
            c = y + 1
            if c < n and minimum[c] < y:
                stack.append(c)
            while stack and minimum[stack[-1]] >= y:
                stack.pop()
            if stack:
                limit[y] = stack[-1]
        start = len(chosen)
        for y in range(x + 1, n):
            intervals = [(y + 1, limit[y])]
            while intervals:
                lo, hi = intervals.pop()
                if lo <= hi:
                    z = minima[y](lo, hi)
                    if later[y][z] <= x:
                        chosen.append((x, y, z))
                        intervals.extend(((lo, z - 1), (z + 1, hi)))
        # Within this row no two triangles can interlace; commit together.
        for _, b, c in chosen[start:]:
            calendars[c].insert(b)
    return chosen


def counting_sort(events, n, key):
    counts = [0] * n
    for event in events:
        counts[key(event)] += 1
    for i in range(1, n):
        counts[i] += counts[i - 1]
    out = [None] * len(events)
    for event in reversed(events):
        i = key(event)
        counts[i] -= 1
        out[counts[i]] = event
    return out


def reconstruct4(n, triangles):
    """Recover every 4-simplex from the exact 2-skeleton of C(n,4)."""
    root_triangles = [bytearray(n) for _ in range(n)]
    by_first = [[] for _ in range(n)]
    for x, y, z in triangles:
        if x == 0:
            root_triangles[y][z] = 1
        else:
            by_first[x].append((y, z))
    facets, root_add, root_drop = [], [], []
    for w in range(1, n - 4):
        # Rotated link vertex order is (w+1,...,n-1,0).
        size = n - w
        link = []
        for a, b in by_first[w]:
            link.append((a - w - 1, b - w - 1, len(link)))
        for a in range(w + 1, n):
            if root_triangles[w][a]:
                link.append((a - w - 1, size - 1, len(link)))
        left, right = [-1] * len(link), [-1] * len(link)
        column, prior = -1, -1
        for i, j, k in counting_sort(
            counting_sort(link, size, itemgetter(0)), size, itemgetter(1)
        ):
            if j != column:
                column, prior = j, -1
            left[k], prior = prior, i
        row, successor = -1, -1
        for i, j, k in counting_sort(
            counting_sort(link, size, lambda e: size - 1 - e[1]),
            size, itemgetter(0),
        ):
            if i != row:
                row, successor = i, -1
            right[k], successor = successor, j
        for i, j, k in link:
            if i == 0 or j == size - 1:
                continue
            if not 0 <= left[k] < i < j < right[k] < size:
                raise ValueError("not a persistent link")
            a, b, c = left[k] + w + 1, i + w + 1, j + w + 1
            if right[k] == size - 1:
                root_add.append((w, a, b, c))
            else:
                d = right[k] + w + 1
                facets.append((w, a, b, c, d))
                root_drop.append((a, b, c, d))
        for a, b in by_first[w]:
            root_triangles[a][b] = 1

    def sort_keys(events):
        for i in (3, 2, 1, 0):
            events = counting_sort(events, n, itemgetter(i))
        return events

    root_add.append((n - 4, n - 3, n - 2, n - 1))
    add, drop = sort_keys(root_add), sort_keys(root_drop)
    pos = 0
    for key in add:
        if pos < len(drop) and drop[pos] < key:
            raise AssertionError("unmatched root deletion")
        if pos < len(drop) and drop[pos] == key:
            pos += 1
        else:
            facets.append((0, *key))
    if pos != len(drop):
        raise AssertionError("unmatched root deletion")
    return facets


def extend4(n, maximal=()):
    if n < 5:
        raise ValueError("a full-dimensional C(n,4) requires at least five vertices")
    mandatory = (
        face for simplex in maximal for face in combinations(sorted(simplex), 3)
    )
    return reconstruct4(n, complete_triangles(n, mandatory))


# The rest is an independent, deliberately nonquadratic replay checker.


def conflict(a, b):
    """Literal strict alternation, not the optimized row conditions."""
    ordered = sorted((rank, family) for family, triple in enumerate((a, b)) for rank in triple)
    labels = [family for _, family in ordered]
    return all(
        ordered[i][0] < ordered[i + 1][0] and labels[i] != labels[i + 1]
        for i in range(5)
    )


def naive_triangles(n, required):
    previous = []
    for a in combinations(range(n), 3):
        if not any(conflict(a, b) for b in required) and not any(
            conflict(a, b) for b in previous
        ):
            previous.append(a)
    return set(previous)


def pulling(n):
    return frozenset(
        (0, a, a + 1, b, b + 1) for a in range(1, n - 3) for b in range(a + 2, n - 1)
    )


def flip_oracle(n):
    """Traverse all triangulations from pulling using six-point circuit flips."""
    circuits = []
    for six in combinations(range(n), 6):
        sides = [
            frozenset(six[:i] + six[i + 1:] for i in range(parity, 6, 2))
            for parity in (0, 1)
        ]
        circuits.append(tuple(sides))
    start = pulling(n)
    found, pending = {start}, [start]
    while pending:
        t = pending.pop()
        for a, b in circuits:
            if a <= t:
                remove, add = a, b
            elif b <= t:
                remove, add = b, a
            else:
                continue
            assert not (add & t)
            moved = (t - remove) | add
            if moved not in found:
                found.add(moved)
                pending.append(moved)
    return found


def scaled_volume(cell):
    # At t_i=i, signed affine determinants are Vandermonde products.
    value = 1
    for a, b in combinations(cell, 2):
        value *= b - a
    return value


def faces(src, r):
    return {f for cell in src for f in combinations(cell, r)}


def audit(n, inputs, answer, expected_triangles, exhaustive):
    cells = frozenset(answer)
    assert len(cells) == len(answer) == (n - 3) * (n - 4) // 2, "wrong cell count"
    assert all(len(s) == 5 and s == tuple(sorted(set(s))) for s in cells)
    assert sum(map(scaled_volume, cells)) == sum(map(scaled_volume, pulling(n))), "wrong volume"
    assert faces(cells, 3) == expected_triangles, "wrong triangle skeleton"
    for r in range(1, 6):
        assert {t for t in inputs if len(t) == r} <= faces(cells, r), "lost prescribed face"
    if exhaustive:
        ref = {
            s for s in combinations(range(n), 5)
            if all(t in expected_triangles for t in combinations(s, 3))
        }
        assert cells == ref, "wrong clique expansion"
    return cells


def check_input(n, inputs, exhaustive, all_extensions=None):
    k = faces(inputs, 3)
    finished = set(complete_triangles(n, k))
    if exhaustive:
        assert finished == naive_triangles(n, k), "not literal greedy"
    T = audit(n, inputs, extend4(n, inputs), finished, exhaustive)
    if all_extensions is not None:
        assert T in all_extensions, "missing from flip oracle"
    return finished


def check_local(rng):
    readings = queries = 0
    for n in (2, 5, 8, 17, 31, 32, 33, 75, 120, 293):
        for force in (None, 0):
            top = CalendarTopology(n, force)
            for _ in range(16):
                cal = Calendar(top)
                history = set()
                for x in range(n):
                    if x:
                        cal.tick(x)
                    assert cal.minimum() == min((b for b in history if b > x), default=n)
                    readings += 1
                    if x + 1 < n:
                        for _ in range(rng.randrange(7)):
                            b = rng.randrange(x + 1, n)
                            history.add(b)
                            cal.insert(b)
                            assert cal.minimum() == min(
                                (v for v in history if v > x), default=n
                            )
                            readings += 1
    for n in (1, 3, 10, 23, 45, 80, 120):
        factory = RMQFactory(n)
        for _ in range(10):
            array = [rng.randrange(13) for _ in range(n)]
            query = factory.build(array)
            for i in range(n):
                for j in range(i, n):
                    idx = query(i, j)
                    assert i <= idx <= j and array[idx] == min(array[i:j + 1])
                    queries += 1
    return readings, queries


def main():
    rng = Random(556604)
    readings, queries = check_local(rng)
    print(f"Calendar literal readings: {readings}; RMQ exhaustive interval queries: {queries}")
    reconstructed = partial = 0
    for n, expected in zip(range(5, 11), (1, 2, 7, 40, 357, 4824)):
        triangs = flip_oracle(n)
        assert len(triangs) == expected
        # The sort fixes random test generation independent of set traversal order.
        for T in sorted(tuple(sorted(tri)) for tri in triangs):
            H = faces(T, 3)
            got = reconstruct4(n, H)
            assert len(got) == len(T) and set(got) == set(T)
            reconstructed += 1
            if n <= 8 or rng.random() < 0.06:
                sample = [s[:4] if rng.random() < 0.40 else s for s in T if rng.random() < 0.38]
                check_input(n, sample, True, triangs)
                partial += 1
        print(f"C({n},4) flip oracle: {len(triangs)} triangulations; all reconstructed")
    for n in range(5, 18):
        for _ in range(12):
            candidates = list(combinations(range(n), 3))
            rng.shuffle(candidates)
            selected = []
            for t in candidates:
                if rng.random() < 0.42 and not any(conflict(t, s) for s in selected):
                    selected.append(t)
            check_input(n, selected, True)
            partial += 1
    for n in (24, 36, 64, 96, 128, 256):
        selected = [s for s in sorted(pulling(n)) if rng.random() < 0.20]
        check_input(n, selected, False)
    n = 7
    H = set(complete_triangles(n, ()))
    T = reconstruct4(n, H)
    mutants = [T[1:], T + T[:1], [(0, 1, 3, 5, 6)] + T[1:]]
    rejected = 0
    for wrong in mutants:
        try:
            audit(n, (), wrong, H, True)
        except AssertionError:
            rejected += 1
        else:
            raise AssertionError("checker accepted a deliberately wrong output")
    print(f"Full skeletons: {reconstructed}; small partial inputs: {partial}; large inputs: 6")
    print(f"Deliberately wrong outputs rejected: {rejected}/{len(mutants)}")


if __name__ == "__main__":
    main()
