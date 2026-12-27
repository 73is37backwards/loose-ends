/* node site/tests/core.js : the mathematics and the search once more, written here in the slowest and plainest way, and compared with the code of the pages
   on small cases. check.js asks whether the results are right; this asks whether every line does what it says. mutants.py proves that it does. */
const path = require('path'), assert = require('assert'), at = p => path.join(__dirname, '../assets', p), eq = assert.deepStrictEqual, done = s => console.log('ok ', s);
const S3 = require(at('s3-core.js')), MIN = require(at('s3-minima.js')), C = require(at('circle-core.js')), R = require(at('race-core.js')), F = require(at('find.js')), W = require(at('spare-core.js'));
let sd = 5; const rnd = n => (sd = sd * 16807 % 2147483647) % n, pick = L => L[rnd(L.length)];

/* ---- triangles ---- */
{
  eq(S3.fan(5), [{ id: 'A2', part: 0, t: [0, 1, 2] }, { id: 'A3', part: 0, t: [0, 1, 3] }, { id: 'A4', part: 0, t: [0, 1, 4] }, { id: 'B2', part: 1, t: [0, 2, 3] }, { id: 'B3', part: 1, t: [0, 3, 4] }, { id: 'C1', part: 2, t: [1, 2, 3] }, { id: 'C2', part: 2, t: [2, 3, 4] }]);
  /* two sides cross when their ends alternate around the circle */
  const cross = (a, b, c, d) => { const L = [[a, 0], [b, 0], [c, 1], [d, 1]].sort((x, y) => x[0] - y[0]).map(x => x[1]).join(''); return L === '0101' || L === '1010'; };
  let n = 0; for (let k = 0; k < 4000; k++) { const s = [], t = []; while (s.length < 3) { const v = rnd(12); if (!s.includes(v)) s.push(v); } while (t.length < 3) { const v = rnd(12); if (!t.includes(v)) t.push(v); } const both = s.filter(v => t.includes(v)), p = s.filter(v => !both.includes(v)), q = t.filter(v => !both.includes(v)), up = L => [...L].sort((a, b) => a - b), want = both.length === 1 && cross(...p, ...q) ? { r: both[0], p: up(p), q: up(q) } : null; eq(S3.clash(s, t), want); n += !!want; } assert(n > 200);
  const r = S3.rng(1); eq([r(), r(), r()], [0.6270739405881613, 0.002735721180215478, 0.5274470399599522]);      // mulberry32, as it is published
  /* the shuffle: from the last place down, each one changes places with one at or before it */
  for (const [n, seed] of [[6, 2], [9, 3], [12, 8]]) { const L = S3.triples(n), g = S3.rng(seed), out = []; for (let i = L.length - 1; i >= 1; i--) { const j = Math.floor(g() * (i + 1)), x = L[i]; L[i] = L[j]; L[j] = x; } for (const t of L) if (out.every(s => !S3.clash(s, t))) out.push(t); eq(S3.randomFull(n, seed), out); }
  eq(MIN.map(m => [m.n, m.min]), [[4, 4], [5, 7], [6, 8], [7, 11], [8, 14], [9, 16], [10, 18], [11, 21], [12, 24]]); done('triangles: clashes, the three parts, the chance and the shuffle');
}

/* ---- circle ---- */
{
  eq(C.LINES, [[0, 1, 3], [1, 2, 4], [2, 3, 5], [3, 4, 6], [4, 5, 0], [5, 6, 1], [6, 0, 2]]); eq(C.M, 83160);
  for (let m = 0; m < 128; m++) { const c = i => m >> i & 1; let first = -1; for (let i = 6; i >= 0; i--) if (new Set([c(i), c((i + 1) % 7), c((i + 3) % 7)]).size === 1) first = i; assert(first >= 0); eq(C.trap(c), first); } eq(C.trap(i => i), -1);
  /* wound t times, the arcs of the triangle lie all in the first half of the circle, or all in the second */
  const wind = (L, m) => { for (let t = 1; t < m; t++) { const s = L.map(a => t * a % m); if (s.every(x => x > 0 && 2 * x < m) || s.every(x => 2 * x > m)) return t; } return 0; };
  let none = 0, late = 0; for (const m of [7, 8, 12, 15, 21, 30, 31, 44]) for (let a = 1; a < m; a++) for (let b = 1; a + b < m; b++) { const L = [a, b, m - a - b], w = wind(L, m); eq(C.winding(...L, m), w, `${L} of ${m}`); none += !w; late = Math.max(late, w / m); const near = [a / m, b / m]; if (L.every(x => { for (let t = 1; t <= 12; t++) if (2 * (t * x % m) % m === 0) return false; return true; })) for (const cap of [1, 2, 3, 12]) eq(C.windingReal(...near, cap), w && w <= cap ? w : 0, `${L} of ${m} up to ${cap}`); } assert(none > 20);
  for (const m of [12, 30]) for (let t = 1; t < 6; t++) for (let p = -40; p < 80; p++) { const x = ((t * p) % m + m) % m; eq(C.stripe(t, p, m), x < m / 2 ? 0 : 1); } eq([C.stripe(1, 0), C.stripe(1, 41579), C.stripe(1, 41580), C.stripe(2, 41580)], [0, 0, 1, 0]);
  /* the first painting, counted in binary, in which no copy of the shape has one colour */
  for (const [n, g] of [[5, [1, 2, 2]], [6, [2, 2, 2]], [7, [1, 2, 4]], [8, [1, 2, 5]], [9, [1, 3, 5]], [12, [1, 2, 9]], [12, [2, 3, 7]], [3, [1, 1, 1]]]) { let want = null; for (let c = 0; c < 2 ** n && !want; c++) { const col = i => Math.floor(c / 2 ** (i % n)) % 2; let ok = true; for (let i = 0; i < n; i++) for (const L of [[0, g[0], g[0] + g[1]], [0, g[1], g[0] + g[1]]]) if (new Set(L.map(x => col(i + x))).size === 1) ok = false; if (ok) want = Array.from({ length: n }, (_, i) => col(i)); } eq(C.dodge(n, g), want, `${g} of ${n}`); }
  assert.strictEqual(C.dodge(7, [1, 2, 4]), null); 
  /* the edge of the map: the nearest shape that is allowed, against all the shapes of a fine grid */
  for (const e of [.05, .1]) for (let i = -8; i <= 24; i += 2) for (let j = -8; j <= 24; j += 3) { const p = [i / 16, j / 16, 1 - i / 16 - j / 16], far = q => Math.hypot(...q.map((v, k) => v - p[k])), [a, b] = C.within(p[0], p[1], e), q = [a, b, 1 - a - b]; if (q.some(v => v < e - 1e-9)) eq(q, 'not allowed', 'within'); let best = 9; for (let x = 0; x <= 60; x++) for (let y = 0; x + y <= 60; y++) best = Math.min(best, far([x, y, 60 - x - y].map(v => e + v / 60 * (1 - 3 * e)))); if (far(q) > best + 1e-9) eq(q, 'nearer to ' + p, 'within'); if (Math.min(...p) >= e && far(q) > 1e-9) eq(q, p, 'within'); }
  done('circle: traps, windings, stripes and the paintings that dodge');
}

/* ---- the board: shapes, their widths and the cuts ---- */
{
  const TAU = 2 * Math.PI, dot = (p, t) => p[0] * Math.cos(t) + p[1] * Math.sin(t), far = (V, t) => Math.max(...V.map(p => dot(p, t))), wide = (V, t) => far(V, t) + far(V, t + Math.PI), near = (a, b, e, s) => assert(Math.abs(a - b) <= e, `${s}: ${a} is not ${b}`), some = (n, r = 1) => Array.from({ length: n }, (_, i) => (i + (rnd(1000) / 1000 - .5) * .7) / n * TAU).map(t => [r * Math.cos(t) + 3, r * Math.sin(t) - 2]);
  /* the area by thin strips, and the least width by trying every direction of a fine circle */
  const strips = V => { let s = 0; const lo = Math.min(...V.map(p => p[1])), hi = Math.max(...V.map(p => p[1])), M = 4000; for (let k = 0; k < M; k++) { const y = lo + (k + .5) * (hi - lo) / M; let a = 1e9, b = -1e9; V.forEach((p, i) => { const q = V[(i + 1) % V.length]; if (p[1] < y !== q[1] < y) { const x = p[0] + (q[0] - p[0]) * (y - p[1]) / (q[1] - p[1]); a = Math.min(a, x); b = Math.max(b, x); } }); if (b > a) s += (b - a) * (hi - lo) / M; } return s; };
  const least = V => { let m = 9; for (let k = 0; k < 7200; k++) m = Math.min(m, wide(V, k / 14400 * TAU)); return m; };
  for (const n of [3, 4, 5, 8, 13, 40]) {
    const V = some(n), B = W.table(V), c = W.middle(V), th = W.thin(V); near(W.area(V), strips(V), 2e-3, 'area'); near(th.w, least(V), 2e-3, 'least width'); near(wide(V, th.dir), th.w, 1e-9, 'the direction of the least width');
    for (let k = 0; k < 40; k++) { const t = rnd(6283) / 1000; near(W.reach(B, t), far(V, t), 1e-4, 'reach'); near(W.width(B, t), wide(V, t), 2e-4, 'width'); } for (let i = 0; i < W.N; i += 7) near(B[2 * i] * W.C[i] + B[2 * i + 1] * W.S[i], far(V, (i + .5) * W.STEP), 1e-9, 'the farthest point');
    if (n < 9) eq(W.corners(B).length, n); near(W.area(W.corners(B)), W.area(V), 1e-3, 'there and back'); assert(V.every((p, i) => { const q = V[(i + 1) % n]; return (q[0] - p[0]) * (c[1] - p[1]) - (q[1] - p[1]) * (c[0] - p[0]) > 0; }), 'the middle is outside');
    /* a cut loses nothing, and what a hand means takes less than any other line through the same point */
    for (let k = 0; k < 6; k++) { const v = V[rnd(n)], z = .1 + rnd(50) / 100, p = [v[0] + (c[0] - v[0]) * z, v[1] + (c[1] - v[1]) * z], m = W.meant(V, p); let best = 9; for (let j = 0; j < 720; j++) { const t = j / 720 * TAU, q = W.cut(V, p, [Math.cos(t), Math.sin(t)]); near(W.area(q.keep) + W.area(q.fall), W.area(V), 1e-9, 'cut'); best = Math.min(best, W.area(q.fall)); } if (m) { near(m.s, best, 2e-3, 'the least cut'); near(m.s, W.area(m.fall), 1e-9, 'its area'); assert(m.fall.every(q => (q[0] - p[0]) * m.n[0] + (q[1] - p[1]) * m.n[1] > -1e-9), 'the wrong side falls'); } }
  }
  /* a shape as wide one way as any other stays so whatever a hand does to it, and goes where it is pulled */
  let pulls = 0; for (const f of [undefined, t => Math.sign(Math.cos(3 * t)), t => .7 * Math.cos(3 * t + 1) - .6 * Math.cos(7 * t)]) { const R = new W.Round(f); for (let k = 0; k < 30; k++) { for (let i = 0; i < W.N; i += 5) near(W.width(R.B, (i + .5) * W.STEP), 1, 1e-4, 'the board is not level'); const V = W.corners(R.B); near(W.thin(V).w, 1, 2e-3, 'thickness of a wheel'); assert(R.v.every(x => Math.abs(x) <= 1), 'it is not convex'); const t = rnd(6283) / 1000, h = .44 + rnd(13) / 100; R.pull(t, h); const got = W.reach(R.B, t); if (Math.abs(got - h) < .012) pulls++; assert(got > .33 && got < .67, 'pulled too far: ' + got); } near(R.ahead(1), R.ahead(1 + TAU), 1e-9, 'a whole turn'); }
  assert(pulls > 80, 'a wheel does not follow the hand: ' + pulls); const T = W.threads(W.table(W.LIMIT)); assert(T.length > 5 && T.every(t => Math.abs(Math.hypot(t[0] - t[2], t[1] - t[3]) - 1) < 1e-3), 'a thread is not 1 long'); eq(W.threads(W.table(W.SQUARE)).length, 0);
  { const A = W.table(W.SQUARE), B = W.table(W.HEXAGON), M = W.mix(A, B, .25); for (const i of [0, 501, 1439]) near(M[i], A[i] * .75 + B[i] * .25, 1e-12, 'between two shapes'); } eq(W.moved([[1, 2]], 3, -1), [[4, 1]]);
  done('the board: areas, widths, cuts and wheels agree with the plain way, and pulled wheels keep the board level');
}

/* ---- race ---- */
{
  const to = (n, f) => Array.from({ length: n }, (_, i) => i + 1).filter(f); eq(to(50, R.room), [1, 2, 4, 8, 9, 12, 16, 18, 20, 24, 25, 28, 32, 36, 40, 44, 48, 49, 50]); eq(to(50, R.sure), [1, 3, 5, 7, 11, 13, 15, 17, 19, 21, 23, 29, 31, 33, 35, 37, 39, 41, 43, 47]);
  eq([1, 8, 440, 441, 1000].map(R.roof), [2, 6, 150, 152, 312]); eq([1, 8, 440, 441, 1000].map(R.floor), [-.625, 1.5, 154.5, 154.375, 359]); eq([R.LIM, R.FROM], [10000, 441]); for (const k of ['tau', 'gold', 'blue', 'T', 'A']) eq(R[k].length, 10001); done('race: where gold can be, what is surely blue, and both bounds');
}

/* ---- search ---- */
{
  /* what a word is worth in each text. It is written twice on purpose: whoever changes one has to think about the other */
  const WORTH = { q: 10, title: 9, who: 9, author: 9, field: 6, year: 6, ref: 6, id: 3, outcome: 5, answer: 5, result: 5, source: 4, level: 3, st: 2.5, prior: 2.5, ver: 1 }, LONG = ['source', 'level', 'st', 'prior', 'ver'], PLACES = Object.keys(WORTH);
  eq(F.fold('Łódź ØSTÉR Straße ıÆŒđ — ’A'), 'lodz oster strase iaod — ’a'); eq(F.words("O’Neill's and Hardy’s l'Hôpital 3n-8, x_1 {T(n)}"), ['oneill', 'and', 'hardy', 'lhopital', '3n', '8', 'x', '1', 't', 'n']);
  /* steps between two words, counted by trying: a letter less, a letter more, another letter, two neighbours swapped */
  const seen = new Map(), apart = (a, b) => { const key = a + ' ' + b; if (seen.has(key)) return seen.get(key); const N = (i, j) => i < 0 || j < 0 ? 99 : !i ? j : !j ? i : Math.min(M(i - 1, j) + 1, M(i, j - 1) + 1, M(i - 1, j - 1) + (a[i - 1] === b[j - 1] ? 0 : 1), i > 1 && j > 1 && a[i - 1] === b[j - 2] && a[i - 2] === b[j - 1] ? M(i - 2, j - 2) + 1 : 99), at = {}, M = (i, j) => i < 0 || j < 0 ? 99 : at[i * 99 + j] ??= N(i, j), d = M(a.length, b.length); seen.set(key, d); return d; };
  for (let k = 0; k < 3000; k++) { const w = () => Array.from({ length: rnd(6) }, () => pick(['a', 'b', 'c'])).join(''), a = w(), b = w(), d = apart(a, b); for (const most of [0, 1, 2]) { const f = F.far(a, b, most); if (d <= most) eq(f, d, `${a} ${b}`); else assert(f > most, `${a} ${b} ${most}: ${f}`); } }
  const slow = (T, text) => {
    const docs = Object.keys(T), exact = [...text.matchAll(/"([^"]+)"/g)].map(m => F.words(m[1])).filter(w => w.length > 1), little = 'a an and are as at be by can do does for from how if in is it its of on or problem problems that the their there this to was what when which who with'.split(' '); let ask = [...new Set(F.words(text))]; if (!ask.length) return null; if (ask.some(w => !little.includes(w))) ask = ask.filter(w => !little.includes(w));
    const all = new Set(docs.flatMap(d => Object.values(T[d]).flatMap(F.words)));
    const rows = ask.map(t => {
      const num = /^\d+$/.test(t), forms = t.length > 3 && !num ? [t.replace(/ies$/, 'y'), t.replace(/s$/, ''), t.replace(/es$/, '')] : [], like = w => w === t ? [1, true] : forms.includes(w) ? [.9, true] : w.startsWith(t) ? num && t.length < 3 ? null : [.7, t.length > 2] : t.length > 3 && !num && w.includes(t) ? [.4, false] : null;
      /* words are looked at in the order in which the texts have them; the best place counts whole, the others a tenth */
      const gather = like => { const got = {}, found = new Set(); for (const w of order) { const k = like(w); if (!k) continue; for (const d of docs) for (const f of PLACES) { if (!T[d][f] || !F.words(T[d][f]).includes(w) || !k[1] && LONG.includes(f)) continue; found.add(w); const p = WORTH[f] * k[0], o = got[d]; got[d] = !o ? [p, f] : p > o[0] ? [p + o[0] / 10, f] : [o[0] + p / 10, o[1]]; } } return { got, found }; };
      const order = [...new Set(docs.flatMap(d => PLACES.flatMap(f => T[d][f] ? F.words(T[d][f]) : [])))]; let r = gather(like), meant = null;
      if (!Object.keys(r.got).length && t.length >= 4 && !num) { const most = t.length >= 8 ? 2 : 1, D = order.filter(w => w.length >= 4 && !/^\d/.test(w)).map(w => { const d = apart(t, w), h = w.length > t.length ? apart(t, w.slice(0, t.length)) : 99; return [Math.min(d <= most ? d : 99, h <= most ? h + .5 : 99), w]; }), best = Math.min(...D.map(x => x[0])); meant = best <= most ? D.filter(x => x[0] === best).map(x => x[1]) : []; r = gather(w => meant.includes(w) ? [.6, true] : null); }
      return { t, ...r, meant, rare: Math.log(1 + docs.length / Math.max(1, Object.keys(r.got).length)) };
    });
    let L = docs.map(d => { const H = rows.filter(r => r.got[d]); let score = H.reduce((s, r) => s + r.got[d][0] * r.rare, 0); if (ask.length > 1) for (const f of ['q', 'title', 'who', 'answer', 'result']) if (T[d][f] && F.words(T[d][f]).join(' ').includes(F.words(text).join(' '))) score += 2 * WORTH[f]; return { d, H, score, w: H.reduce((s, r) => s + r.rare, 0) }; }).filter(x => x.H.length);
    L = L.filter(x => exact.every(p => Object.values(T[x.d]).some(t => (' ' + F.words(t).join(' ') + ' ').includes(' ' + p.join(' ') + ' ')))); const whole = L.filter(x => x.H.length === ask.length), some = !whole.length && L.length > 0; if (whole.length) L = whole; else { const top = Math.max(...L.map(x => x.w)); L = L.filter(x => Math.abs(x.w - top) < 1e-9); }
    return { score: Object.fromEntries(L.map(x => [x.d, +x.score.toFixed(9)])), some, meant: rows.filter(r => r.meant && r.meant.length).map(r => [r.t, r.meant[0]]), found: [...new Set(rows.flatMap(r => [...r.found]))].sort() };
  };
  const V = 'hardy hardys inequality inequalities graph graphs hypergraph prime primes primed box boxes the of is a and for 56 560 5601 7 71 72 bound boundary bounded abcd abdc abce saturation saturated erdos erdős constant constants konstant set sets sat ab abs'.split(' '), slip = w => { const i = rnd(w.length), k = rnd(4); return k === 0 ? w.slice(0, i) + w.slice(i + 1) : k === 1 ? w.slice(0, i) + 'q' + w.slice(i) : k === 2 ? w.slice(0, i) + 'z' + w.slice(i + 1) : w.slice(0, i) + (w[i + 1] || '') + w[i] + w.slice(i + 2); };
  let hits = 0, partial = 0, guessed = 0; for (let k = 0; k < 160; k++) { const T = {}; for (let d = 0; d < 5; d++) { T['d' + d] = {}; for (const f of PLACES) if (rnd(3) === 0) T['d' + d][f] = Array.from({ length: 1 + rnd(4) }, () => pick(V)).join(' '); } const ix = F.index(T);
    for (let j = 0; j < 12; j++) { const L = Array.from({ length: 1 + rnd(3) }, () => { const w = pick(V), r = rnd(10); return r < 5 ? w : r < 7 ? w.slice(0, 1 + rnd(w.length)) : slip(w); }), text = rnd(6) === 0 ? `"${pick(V)} ${pick(V)}" ${L[0]}` : rnd(9) === 0 ? `"${L[0]}"` : L.join(' '), a = F.query(ix, text), b = slow(T, text); if (!a || !b) { eq(a, b); continue; }
      eq({ score: Object.fromEntries(a.list.map(d => [d, +a.score.get(d).toFixed(9)])), some: a.some, meant: a.meant.map(([t, w]) => [t, F.words(w)[0]]), found: [...a.found].sort() }, { ...b, score: Object.fromEntries(a.list.map(d => [d, b.score[d]])) }, text); eq(a.list.length, Object.keys(b.score).length, text); for (let i = 1; i < a.list.length; i++) assert(a.score.get(a.list[i - 1]) >= a.score.get(a.list[i]), 'the best is not the first: ' + text); hits += a.list.length > 0; partial += a.some; guessed += a.meant.length > 0; } }
  assert(hits > 800 && partial > 100 && guessed > 60, `${hits} ${partial} ${guessed}`);
  /* the reason on the card, to the letter */
  const T = { a: { q: 'Is it true?', title: 'Bounds of Gelfand', who: 'Bošković, Łukasz', year: '1976', ref: 'Problem 12, Conjecture 5b, arXiv 2306', st: 'We ask how large the largest member of a family can be when no two members meet in exactly one point, a question that goes back to Kővári and was put again by others much later on.', prior: 'x'.repeat(4) + ' ' + 'word '.repeat(16) + 'pear', ver: 'y'.repeat(88) + ' plum' }, b: { q: 'Gelfand once more', st: 'nothing' } }, ix = F.index(T), why = (s, d = 'a', seen = T[d].q) => F.why(ix, F.query(ix, s), d, seen);
  eq(why('gelfand'), ['Full name', 'Bounds of Gelfand']); eq(why('boskovic'), ['Posed by', 'Bošković, Łukasz']); eq(why('5b'), ['Reference', 'Conjecture 5b']); eq(why('2306'), ['Reference', 'arXiv 2306']); eq(why('1976'), null); eq(why('true'), null); eq(why('gelfand', 'b'), null); eq(why('gelfand nothing', 'b'), ['Statement', 'nothing']); eq(why('true bounds 5b'), why('bounds 5b'));
  eq(why('largest'), ['Statement', 'We ask how large the largest member of a family can be when no two members …']); eq(why('kovari'), ['Statement', '… a question that goes back to Kővári and was put again by others much later …']); eq(why('later'), ['Statement', '… and was put again by others much later on.']); eq(why('ask'), ['Statement', 'We ask how large the largest member of a family can be when no two members …']);
  eq(why('pear'), ['Prior work', T.a.prior]); eq(why('plum'), ['Verification', '… plum']); eq(why('gelfand pear')[0], 'Prior work'); eq(why('pear gelfand')[0], 'Prior work'); { const x = F.index({ a: { st: 'one ' + 'z'.repeat(60) + '-pear ' + 'two '.repeat(12) } }); eq(F.why(x, F.query(x, 'pear'), 'a', ''), ['Statement', '… pear ' + 'two '.repeat(12).trim() + ' …'.repeat(0)]); }
  eq(F.query(ix, 'boskovik').meant, [['boskovik', 'Bošković']]); eq(F.query(ix, 'gelfnad').meant, [['gelfnad', 'Gelfand']]);
  /* a long text is cut to at most 84 letters with the name of its place: whole words, from the first one that begins less than 36 letters before the word */
  for (let k = 0; k < 1500; k++) { const L = Array.from({ length: 8 + rnd(16) }, () => 'w'.repeat(1 + rnd(9))), i = rnd(L.length); L[i] = 'Pear'; const [f, name] = pick([['st', 'Statement'], ['ver', 'Verification'], ['source', 'Source']]), t = L.join(' '), P = L.map((_, j) => L.slice(0, j).join(' ').length + (j ? 1 : 0)), x = F.index({ a: { [f]: t } }), got = F.why(x, F.query(x, 'pear'), 'a', '');
    let a = 0; if (P[i] > 36) while (P[a] < P[i] - 35 && a < i) a++; let b = L.length; if (t.length - P[a] > 84 - name.length) while (P[b - 1] + L[b - 1].length > P[a] + 84 - name.length) b--; eq(got, [name, t.length < 90 ? t : (a ? '… ' : '') + L.slice(a, b).join(' ') + (b < L.length ? ' …' : '')]); }
  done(`search: ${hits} answers are those of the plain version, and the reasons are right to the letter`);
}
