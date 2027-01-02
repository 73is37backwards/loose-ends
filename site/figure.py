"""The figure of a problem that has no object of its own: its proof in Lean, seen from the result. The result is in the middle, and every theorem
hangs from one that uses it, on a ring as far out as there are steps between them. Nothing is invented: the pieces and the threads are those of
trees.py, one thread for each piece, and the colours mean what they mean in the page of the proof. build.py writes one picture for each theme."""
import math, re

W, H, REACH, CENTRE, FINE = 560, 526, 226, 20, 4      # the size of every picture, how far the last ring is, the dot of the result, and how many parts a unit has
SIZES = (1.6, 2.2, 3, 4, 5.5, 7.5, 10, 13)      # few sizes, so that all the dots of one size are one line of the drawing


def colours(css):
    """the inks of the style sheet, for the light theme and for the dark one"""
    found = {k: pair for k, *pair in re.findall(r"--(ink|blue|sun|red|leaf):light-dark\((#\w+),(#\w+)\)", css.replace(" ", ""))}
    return [{k: v[i] for k, v in found.items()} for i in (0, 1)]


def hang(tree):
    """the nearest way from the result to every theorem. Returns what hangs from each piece, its ring, and the pieces from the middle out. Several headlines are tied to one result, -1"""
    A, heads = tree["all"], tree["heads"]; top = heads[0] if len(heads) == 1 else -1
    kids = {top: list(heads) if top < 0 else []}; ring = {top: 0, **({h: 1 for h in heads} if top < 0 else {})}; line = [top, *kids[top]]
    for i in line:      # the list grows while it is read
        L = kids.setdefault(i, [])
        for c in sorted(A[i]["u"]) if i >= 0 else ():
            if c not in ring: ring[c] = ring[i] + 1; L.append(c); line.append(c)
    return kids, ring, line


def places(tree):
    """the place and the size of every piece: each one has a slice of the circle of its own, inside the slice of the one that holds it, so no thread crosses another"""
    kids, ring, line = hang(tree); last = max(ring.values()); many = [0] * (last + 1); wide = {}
    for i in line: many[ring[i]] += 1
    for i in reversed(line): wide[i] = sum(wide[c] for c in kids[i]) or 1
    share = {i: n ** .85 for i, n in wide.items()}; slices = {line[0]: (-math.pi / 2, 1.5 * math.pi)}
    for i in line:
        a, b = slices[i]; each = (b - a) / (sum(share[c] for c in kids[i]) or 1)
        for c in kids[i]: slices[c] = (a, a + each * share[c]); a = slices[c][1]
    R = [0]; done = 0; rest = len(line) - 1
    for k in range(1, last + 1): done += many[k]; R.append(REACH * (.2 + .8 * (.5 * math.sqrt(done / rest) + .5 * (k / last) ** .8)))
    out = {}
    for i in line:
        k = ring[i]; a, b = slices[i]; gap = min(R[k] - R[k - 1] if k else REACH, R[k + 1] - R[k] if kids[i] else REACH)
        out[i] = (R[k], (a + b) / 2, CENTRE if not k else max([s for s in SIZES if s <= min(16 * .86 ** k, (b - a) * R[k] * .4, gap * .42)], default=SIZES[0]))
    return kids, line, out


def draw(tree, outcome, ink):
    """the picture, as a file. Dots are lines of no length with round ends: that is the shortest way to write many"""
    A = tree["all"]; kids, line, at = places(tree); used = {}; threads = []; dots = {}
    for d in A:
        for c in d["u"]: used[c] = used.get(c, 0) + 1
    def point(r, a): return f"{round(r * math.cos(a) * FINE)} {round(r * math.sin(a) * FINE)}"
    for i in line:
        for c in kids[i]:
            (r, a, _), (s, b, size) = at[i], at[c]; a = a if r else b; half = (r + s) / 2
            threads.append(f"M{point(r, a)}C{point(half, a)} {point(half, b)} {point(s, b)}")
            dots.setdefault((size, "ink" if not A[c]["u"] else "sun" if used.get(c, 0) > 1 else "blue"), []).append(f"M{point(s, b)}h0")
    return (f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="{-W * FINE // 2} {-H * FINE // 2} {W * FINE} {H * FINE}" width="{W}" height="{H}" fill="none" stroke-linecap="round">'
            + (f'<path stroke="{ink["ink"]}" stroke-opacity=".36" stroke-width="{1.5 * FINE:g}" d="{"".join(threads)}"/>' if threads else "")
            + "".join(f'<path stroke="{ink[k]}" stroke-width="{2 * s * FINE:g}" d="{"".join(L)}"/>' for (s, k), L in sorted(dots.items()))
            + f'<circle r="{CENTRE * FINE}" fill="{ink["red" if outcome == "Refuted" else "leaf"]}"/></svg>\n')


def caption(tree):
    """what it is, and how many pieces there are"""
    n = sum(d["k"] == "theorem" for d in tree["all"]) - (len(tree["heads"]) == 1)
    if not n: return "The Lean development is a single theorem: the result."
    gold = " Gold ones serve several others." if any(sum(i in d["u"] for d in tree["all"]) > 1 for i in range(len(tree["all"]))) else ""
    return "The Lean development, seen from the result: " + ("one theorem, which it uses." if n == 1 else f"{n} theorems, each tied to one that uses it.{gold}")
