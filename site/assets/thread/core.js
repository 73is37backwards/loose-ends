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
  /* the last touch to a disc painted by hand: when it is almost there, splinters go and each edge moves a hair, never more. If that is not enough, the disc stays as it was painted */
  const ease = (N, p, most = .020) => {
    const L = N.map(n => n / G), at = q => read(q, L).sum, thin = lim => { let q = p; for (;;) { const S = steps(q.cuts), i = S.length > 2 ? S.findIndex(s => s[1] < lim) : -1; if (i < 0) return q; const j = (i + 1) % S.length, was = q; q = build(S.filter((_, k) => k !== i && k !== j).map(s => s[0]), x => col(was, x)); } };
    if (at(p) < 1e-6) return p; for (const lim of [0, .012, .024]) { const h = thin(lim), n = h.cuts.length; if (!n) continue; let cuts = [...h.cuts], s = at(h);
      const make = c => build(c, x => { let i = n - 1; for (let k = 0; k < n; k++) if (mod1(x - c[k]) < mod1(c[(k + 1) % n] - c[k])) { i = k; break; } return h.c ^ i & 1; });
      for (const d of [.008, .004, .002, .001]) for (let k = 0, go = true; go && k < 5 && s > 1e-6; k++) { go = false; for (let i = 0; i < n && s > 1e-6; i++) for (const q of [d, -d]) { const x = cuts[i] + q; if (Math.abs(x - h.cuts[i]) > most || mod1(x - cuts[(i + n - 1) % n]) < .006 || mod1(cuts[(i + 1) % n] - x) < .006) continue; const c = [...cuts]; c[i] = x; const v = at(make(c)); if (v < s - 1e-9) { cuts = c; s = v; go = true; } } }
      if (s <= 1e-6) return make(cuts); }
    return p;
  };
  /* near enough to be shown the answer: the needles agree for less than a tenth of the turn, or the pieces lie almost as in the best disc. And a disc to begin with, that is not near */
  const differ = (p, q) => { let n = 0; for (let i = 0; i < G; i++) if (col(p, (i + .5) / G) !== col(q, (i + .5) / G)) n++; return n / G; };
  const almost = (N, p) => { const s = read(p, N.map(n => n / G)).sum; return s < .10 || s < .20 && differ(p, close(solve(N), p)) < .10; };
  const START = { cuts: [.01, .09, .14, .22, .3, .47, .72, .79], c: 1 }, fresh = (N, p) => [p, START, ...[1, 2, 3, 4, 5, 6].map(stripes)].find(q => read(q, N.map(n => n / G)).sum >= .15 && !almost(N, q)) || START;
  /* seven triangles that have a way out, for the hand to find it: the needles, and how many equal pairs of pieces are enough. And then as many more as one wants */
  const DUELS = [[200, 300], [140, 170], [100, 110], [150, 290], [70, 280], [110, 280], [80, 320]].map(([a, b]) => [0, a, a + b]), wild = r => { for (;;) { const a = 60 + Math.floor(r() * 66) * 10, b = 60 + Math.floor(r() * 66) * 10, N = [0, a, a + b]; if (G - a - b < 60 || kind(N)) continue; const g = gaps(N), t = C.winding(...g.map(v => v * C.M / G)); if (t < 8 && Math.min(...g.map(v => { const x = t * v / G % .5; return Math.min(x, .5 - x); })) / t > .02) return N; } };
  const reds = (N, j) => { const L = []; for (let x = 0; x < G; x++) { const M = [...N]; M[j] = x; if (Math.min(...gaps(M)) >= LEAST && kind(M)) L.push(x); } return L; };
  /* ---- seven points and seven triangles. A colouring is a number of seven bits; the triangle of stop k is what the needles touch after k sevenths ---- */
  const bit = (m, i) => m >> i & 1, line = k => C.LINES[(7 - k) % 7], one = (m, k) => { const [a, b, c] = line(k); return bit(m, a) === bit(m, b) && bit(m, b) === bit(m, c); }, caught = m => [0, 1, 2, 3, 4, 5, 6].filter(k => one(m, k)), ones = m => { let n = 0; for (; m; m &= m - 1) n++; return n; }, twins = m => { const a = ones(m), b = 7 - a; return (a * (a - 1) + b * (b - 1)) / 2; };
  return { G, HOME, LEAST, mod1, near, plain, col, steps, build, over, tidy, stripes, sectors, read, gaps, kind, solve, close, escape, ease, almost, fresh, DUELS, wild, reds, bit, line, one, caught, ones, twins, START };
})();
