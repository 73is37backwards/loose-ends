/* The mathematics of the disc, without a picture. Angles are in turns, clockwise. A painting is { cuts, c }: where the colour changes, in order, and the colour after the first cut. */
window.Disc = (() => {
  'use strict';
  const C = window.Circle, G = 840, HOME = [0, 120, 360], LEAST = 48, mod1 = x => { x -= Math.floor(x); return x >= 1 ? 0 : x; }, near = x => x - Math.round(x), plain = c => ({ cuts: [], c });
  const col = (p, x) => { const L = p.cuts; if (!L.length) return p.c; x = mod1(x); let a = 0, b = L.length; while (a < b) { const m = a + b >> 1; if (L[m] <= x) a = m + 1; else b = m; } return a ? p.c ^ (a - 1 & 1) : p.c ^ 1; };
  /* the places in order, those that are the same taken once, each with the length up to the next one */
  const steps = pts => { const L = pts.map(mod1).sort((a, b) => a - b).filter((x, i, A) => !i || x - A[i - 1] > 1e-9); if (L.length > 1 && L[0] + 1 - L[L.length - 1] < 1e-9) L.pop(); return L.map((x, i) => [x, (i + 1 < L.length ? L[i + 1] : L[0] + 1) - x]); };
  const build = (pts, f) => { const S = steps(pts); if (!S.length) return plain(f(0)); const v = S.map(([x, l]) => f(x + l / 2)), keep = S.map((_, i) => i).filter(i => v[i] !== v[(i + v.length - 1) % v.length]); return keep.length ? { cuts: keep.map(i => S[i][0]), c: v[keep[0]] } : plain(v[0]); };
  /* q on the arc of this length from a, and p on the rest */
  const over = (p, a, len, q) => len >= 1 ? q : len <= 0 ? p : build([...p.cuts, ...q.cuts, a, a + len], x => mod1(x - a) < len ? col(q, x) : col(p, x));
  /* no splinters: an arc too thin to be seen goes */
  const tidy = p => { let L = steps(p.cuts); for (;;) { const i = L.length > 2 ? L.findIndex(s => s[1] < .003) : -1; if (i < 0) return p; const j = (i + 1) % L.length, gone = new Set([L[i][0], L[j][0]]), was = p; p = build(L.map(s => s[0]).filter(x => !gone.has(x)), x => col(was, x)); L = steps(p.cuts); } };
  const stripes = t => ({ cuts: Array.from({ length: 2 * t }, (_, i) => i / (2 * t)), c: 0 }), sectors = L => build(L.map((_, i) => (i - .5) / L.length), x => L[Math.floor(mod1(x + .5 / L.length) * L.length)]);
  /* where on the turn the three needles read one colour */
  const read = (p, N) => { const S = steps(N.flatMap(n => p.cuts.map(x => x - n))), V = []; let sum = 0; for (const [y, l] of S.length ? S : [[0, 1]]) { const c = col(p, N[0] + y + l / 2); if (c === col(p, N[1] + y + l / 2) && c === col(p, N[2] + y + l / 2)) { V.push([y, l, c]); sum += l; } } return { V, sum }; };
  /* ---- the distances that no disc escapes: '' when there is a way out, 'd' for a diameter ---- */
  const gaps = N => { const [a, b, c] = [...N].sort((x, y) => x - y); return [b - a, c - b, G - c + a]; };
  const kind = N => { const g = gaps(N).sort((x, y) => x - y); if (g[2] === G / 2) return 'd'; const s = C.SPECIAL.find(q => q.g.every((v, i) => v * G / q.n === g[i])); return s ? s.g.join(' : ') : ''; };
  /* the best painting we know for these distances */
  const solve = N => { const k = kind(N); if (!k) return stripes(C.winding(...gaps(N).map(v => v * C.M / G))); if (k === 'd' || k === '1 : 2 : 4') return stripes(k === 'd' ? 1 : 2); const s = C.SPECIAL.find(q => q.g.join(' : ') === k); return sectors(C.dodge(s.n, s.g)); };
  /* the painting for these distances that changes least: the one there is, if it is already as good and not much busier; if not, the best one, turned (and with its colours changed over) until it covers as much of the old one as it can */
  const close = (q, p) => { const n = 168, row = q => Uint8Array.from({ length: n }, (_, i) => col(q, (i + .5) / n)), was = row(p), new_ = row(q); let top = -1, at = 0, flip = 0; for (let s = 0; s < n; s++) { let same = 0; for (let i = 0; i < n; i++) if (new_[i < s ? i - s + n : i - s] === was[i]) same++; for (const f of [0, 1]) { const v = f ? n - same : same; if (v > top) { top = v; at = s / n; flip = f; } } } return build(q.cuts.map(x => x + at), x => col(q, x - at) ^ flip); };
  const escape = (N, p) => { const L = N.map(n => n / G), q = solve(N); return read(p, L).sum <= read(q, L).sum + 1e-7 && p.cuts.length <= 2.2 * q.cuts.length ? p : close(q, p); };
  const reds = (N, j) => { const L = []; for (let x = 0; x < G; x++) { const M = [...N]; M[j] = x; if (Math.min(...gaps(M)) >= LEAST && kind(M)) L.push(x); } return L; };
  /* ---- seven points and seven triangles. A colouring is a number of seven bits; the triangle of stop k is what the needles touch after k sevenths ---- */
  const bit = (m, i) => m >> i & 1, line = k => C.LINES[(7 - k) % 7], one = (m, k) => { const [a, b, c] = line(k); return bit(m, a) === bit(m, b) && bit(m, b) === bit(m, c); }, caught = m => [0, 1, 2, 3, 4, 5, 6].filter(k => one(m, k)), ones = m => { let n = 0; for (; m; m &= m - 1) n++; return n; }, twins = m => { const a = ones(m), b = 7 - a; return (a * (a - 1) + b * (b - 1)) / 2; };
  return { G, HOME, LEAST, mod1, near, plain, col, steps, build, over, tidy, stripes, sectors, read, gaps, kind, solve, close, escape, reds, bit, line, one, caught, ones, twins, START: { cuts: [.01, .09, .14, .22, .3, .47, .72, .79], c: 1 } };
})();
