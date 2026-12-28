/* node site/tests/check.js : checks the mathematics the pages show. Expected last line: "all checks passed". */
'use strict';
const fs = require('fs'), path = require('path'), assert = require('assert');
const at = p => path.join(__dirname, '..', p), root = p => path.join(__dirname, '../..', p);
const S3 = require(at('assets/s3-core.js')), MIN = require(at('assets/s3-minima.js')), C = require(at('assets/circle-core.js'));
const done = m => console.log('ok  ' + m);

/* the clash rule against real segment crossings on a parabola, as in problems/oneill_spiro_s3/scripts/verify.py */
const area = (i, j, k) => (j - i) * (k * k - i * i) - (k - i) * (j * j - i * i);
const cross = ([a, b], [c, d]) => area(a, b, c) * area(a, b, d) < 0 && area(c, d, a) * area(c, d, b) < 0;
{
  const T = S3.triples(9); let hits = 0;
  for (const s of T) for (const t of T) {
    const sh = s.filter(v => t.includes(v));
    const real = sh.length === 1 && cross(s.filter(v => v !== sh[0]), t.filter(v => v !== sh[0]));
    assert.strictEqual(!!S3.clash(s, t), real, `${s} ${t}`); hits += real;
  }
  assert(hits > 0); done(`clash rule equals segment crossing, 9 points, ${hits} clashing ordered pairs`);
}

const full = (n, F) => {
  for (let i = 0; i < F.length; i++) for (let j = i + 1; j < F.length; j++) if (S3.clash(F[i], F[j])) return false;
  return S3.fits(n, F).length === 0;
};
{
  let pairs = 0, missing = 0;
  for (let n = 3; n <= 36; n++) {
    const F = S3.fan(n).map(x => x.t), have = new Set(F.map(S3.key));
    assert.strictEqual(have.size, 3 * n - 8); assert(full(n, F), 'fan ' + n);
    pairs += F.length * (F.length - 1) / 2; missing += S3.triples(n).length - F.length;
  }
  assert.deepStrictEqual([pairs, missing], [57222, 64328]);
  assert(!full(5, S3.fan(5).map(x => x.t).slice(1)), 'a fan without one triangle must not be full');
  done('3n-8 construction is full for n=3..36; same counts as verify.py');
}
{
  for (const s of [1, 2, 3, 4, 5, 6]) assert(full(24, S3.randomFull(24, s)));
  done(`random families are full (seed 2: ${S3.randomFull(24, 2).length} triangles)`);
}

/* Exact minima by branch and bound, independent of the SAT solver. An unchosen triangle must be hit:
   take one that is neither chosen nor blocked; some member of its closed neighbourhood is in the family. */
function hasFull(n, k) {
  const T = S3.triples(n), N = T.length;
  const nb = T.map((s, i) => T.reduce((m, t, j) => i === j || S3.clash(s, t) ? m | 1n << BigInt(j) : m, 0n));
  const list = nb.map(m => T.map((_, j) => j).filter(j => m >> BigInt(j) & 1n));
  const seen = new Set();
  const go = (left, covered, banned) => {
    let best = null;
    for (let i = 0; i < N; i++) if (!(covered >> BigInt(i) & 1n)) {
      const o = list[i].filter(j => !((covered | banned) >> BigInt(j) & 1n));
      if (!best || o.length < best.length) best = o;
      if (!o.length) return false;
    }
    if (!best) return true;
    if (!left) return false;
    const id = left + ':' + covered + ':' + banned; if (seen.has(id)) return false;
    for (const j of best) { if (go(left - 1, covered | nb[j], banned)) return true; banned |= 1n << BigInt(j); }
    seen.add(id); return false;
  };
  return go(k, 0n, 0n);
}
for (const { n, min, family } of MIN) { assert.strictEqual(new Set(family.map(S3.key)).size, min); assert(full(n, family), 'minimum family ' + n); }
done('every listed minimum family is full and has the stated size, n=' + MIN.map(m => m.n).join(','));
{ /* the branching itself against plain enumeration of all 2^20 families on six points */
  const T = S3.triples(6), N = T.length, nb = T.map((s, i) => T.reduce((m, t, j) => i === j || S3.clash(s, t) ? m | 1 << j : m, 0)), sizes = new Set();
  for (let F = 1; F < 1 << N; F++) {
    let dom = 0, k = 0, good = true;
    for (let i = 0; i < N && good; i++) if (F >> i & 1) { if ((nb[i] & F) !== 1 << i) good = false; dom |= nb[i]; k++; }
    if (good && dom === (1 << N) - 1) sizes.add(k);
  }
  const least = Math.min(...sizes); assert.strictEqual(least, MIN.find(m => m.n === 6).min);
  for (let k = 1; k <= 12; k++) assert.strictEqual(hasFull(6, k), k >= least);
  done(`plain enumeration on six points agrees: full families have ${[...sizes].sort((a, b) => a - b).join(', ')} triangles`);
}
const upto = +(process.argv[2] || 10);
for (const { n, min } of MIN) if (n <= upto) { assert(hasFull(n, min)); assert(!hasFull(n, min - 1), 'smaller family for ' + n); done(`n=${n}: ${min} is the minimum, by exhaustive branching`); }

/* the circle */
for (let c = 0; c < 128; c++) assert(C.trap(i => c >> i & 1) >= 0);
assert.strictEqual(C.dodge(7, [1, 2]), null); done('all 128 colourings of seven points contain a one-coloured 1:2:4');
for (const { g, n } of C.SPECIAL.slice(1)) {
  const p = C.dodge(n, g); assert(p);
  for (let i = 0; i < n; i++) for (const s of g.slice(0, 2)) assert(new Set([p[i], p[(i + s) % n], p[(i + g[0] + g[1]) % n]]).size === 2);
}
done('1:2:5, 1:2:9 and 2:3:7 can be dodged exactly on their own polygon');
{
  const m = 840, bad = []; let tested = 0;
  for (let a = 1; 3 * a <= m; a++) for (let b = a; a + 2 * b <= m; b++) {
    const c = m - a - b, t = C.winding(a, b, c, m); tested++;
    if (!t && 2 * c !== m) bad.push([a, b, c]);
    if (t && tested % 97 === 0) for (let p = 0; p < m; p++) for (const q of [a, b]) {
      const k = x => C.stripe(t, x, m); assert(!(k(p) === k(p + q) && k(p) === k(p + a + b)), `${a} ${b} ${c}`);
    }
  }
  const want = C.SPECIAL.map(({ g, n }) => g.map(x => x * m / n)).map(String).sort();
  assert.deepStrictEqual(bad.map(String).sort(), want); done(`${tested} shapes on a grid of 840: only the four special ones and the diameters resist`);
}

/* the shapes on the board: the weights that the page and the paper give, and which of them have something to spare */
{
  const F = require(at('assets/spare-core.js')), near = (a, b, e, s) => assert(Math.abs(a - b) < e, `${s}: ${a}, not ${b}`), thick = (V, e, s) => near(F.thin(V).w, 1, e, s);
  near(F.BEST, (Math.PI + Math.sqrt(3)) / 6, 1e-15, 'the limit'); near(F.area(F.LIMIT), F.BEST, 1e-5, 'the hexagon cut by the thread'); near(F.area(F.HEXAGON), Math.sqrt(3) / 2, 1e-12, 'the hexagon'); near(F.area(F.QUARTER), Math.PI / 4, 2e-5, 'the quarter'); near(F.area(F.DISC), Math.PI / 4, 2e-5, 'the circle'); near(F.close(55, 2).area, .80052, 2e-5, 'the example of the paper');
  for (const [n, V] of [['square', F.SQUARE], ['quarter', F.QUARTER], ['circle', F.DISC], ['hexagon', F.HEXAGON], ['limit', F.LIMIT]]) thick(V, 2e-5, n); { const R = new F.Round(t => Math.sign(Math.cos(3 * t))); near(F.area(F.corners(R.B)), (Math.PI - Math.sqrt(3)) / 2, 2e-3, 'the triangle of three arcs'); }
  /* sharpened, a tip ten times smaller each time: the weight grows and stays below the limit, and every corner is held by a thread */
  let was = 0; for (let n = 0; n < 7; n++) { const C = F.close(60 - 6 * 10 ** -n, 2.4 * 10 ** -n); thick(C.V, 2e-4, 'sharpened ' + n); assert(C.area > was && C.area < F.BEST, 'the weight does not grow towards the limit'); if (n) near((F.BEST - was) / (F.BEST - C.area), 10, 1.8, 'ten times nearer'); was = C.area; for (const t of C.web) near(Math.hypot(t[0] - t[2], t[1] - t[3]), 1, 1e-9, 'a thread'); }
  /* what is said about cutting: the quarter, the circle and the shapes of the last scene have nothing to spare; the square and the limit have */
  /* a grid of places, close to the sides too, where a cut would take only a thin piece */
  const slow = V => { let best = 1e9; for (let i = 0; i < V.length; i++) { const a = V[i], b = V[(i + 1) % V.length], L = Math.hypot(b[0] - a[0], b[1] - a[1]); if (L < 1e-6) continue; let w = 0; for (const c of V) w = Math.max(w, (b[0] - a[0]) * (c[1] - a[1]) - (b[1] - a[1]) * (c[0] - a[0])); best = Math.min(best, w / L); } return best; };
  let tried = 0; const inside = (V, p) => V.every((a, i) => { const b = V[(i + 1) % V.length]; return (b[0] - a[0]) * (p[1] - a[1]) - (b[1] - a[1]) * (p[0] - a[0]) >= 0; }), cuts = (V, n = 40) => { const X = V.map(p => p[0]), Y = V.map(p => p[1]), a = Math.min(...X), b = Math.max(...X), c = Math.min(...Y), d = Math.max(...Y), L = [], at = k => { const u = k / n; return u < .1 ? u * u * 10 : u > .9 ? 1 - (1 - u) ** 2 * 10 : u; }; for (let i = 0; i < n; i++) for (let j = 0; j < n; j++) { const p = [a + (b - a) * at(i + .5), c + (d - c) * at(j + .5)]; if (!inside(V, p)) continue; const m = F.meant(V, p); if (!m || m.s <= F.LEAST) continue; const q = F.judge(V, m); if (++tried % 23 === 0) near(q.thin.w, slow(q.keep), 1e-12, 'the least width, found going round'); L.push({ ...q, p }); } return L; };
  /* the weight is exact: each edge of the drawing that lies on an arc misses a slice, whose size follows from the length of the edge */
  for (const [g, s] of [[55, 2], [59, .4]]) { const q = F.close(g, s), n = q.V.length, z = s * Math.PI / 180, slice = (R, w) => R * R / 2 * (w - Math.sin(w)); let x = F.area(q.V) + 12 * slice(.5, z / 6); q.V.forEach((a, i) => { const b = q.V[(i + 1) % n]; for (const R of [q.tip, 1 - q.tip]) if (Math.abs(Math.hypot(...a) - R) < 1e-12 && Math.abs(Math.hypot(...b) - R) < 1e-12) x += slice(R, 2 * Math.asin(Math.hypot(a[0] - b[0], a[1] - b[1]) / 2 / R)); }); near(q.area, x, 1e-13, 'the weight with its slices'); }
  assert.strictEqual(F.DISC.length, F.N, 'the circle has a corner for each direction'); assert.strictEqual(new Set(F.threads(F.table(F.DISC)).map(t => t[4] % (F.N / 2))).size, 36); assert.strictEqual(F.threads(F.table(F.DISC)).length, 36, 'a thread of the circle is drawn twice');
  const good = V => cuts(V).filter(q => q.good); assert.deepStrictEqual([good(F.FINE.quarter).length, good(F.DISC).length], [0, 0]); assert(good(F.SQUARE).length > 200, 'nothing to spare in the square');
  /* what falls off the limit holds no thread: neither the point where all of them are pinned nor a point of the round side */
  const L = good(F.FINE.limit); assert(L.length > 50, 'nothing to spare in the limit'); for (const q of L) assert(q.fall.every(p => Math.hypot(...p) > 1e-9 && (Math.hypot(...p) < 1 - 1e-9 || Math.abs(p[1]) > .5 - 1e-9)), 'the limit lets go of a point that holds a thread');
  done('the shapes on the board weigh what the page and the paper say, and only the square, the hexagon and the limit have something to spare');
}

/* the board and its house: every number that the page says, and the boards of the two papers */
{
  const H = require(at('assets/windows-core.js')), { EMPTY, DOT, count, read, PAPER, SIXTEEN } = H, h = new H.House(14), g = new H.House(16), eq = assert.deepStrictEqual; eq([h.windows, g.windows, ...new Set(h.corner.map(L => L.length))], [546, 720, 39]);
  /* the board with 37 pieces is the one that the proof of the lower bound uses */
  const data = JSON.parse(fs.readFileSync(at('../problems/zarankiewicz_rl_14x4/data/lower37.json'))).flat(), mate = data.map((v, x) => v < 0 ? EMPTY : v === 0 ? DOT : data.findIndex((w, y) => w === v && y !== x)); eq(PAPER, mate); eq([count(PAPER), h.lit(PAPER), h.all(PAPER)], [{ dots: 20, pairs: 17, lamps: 2, pieces: 37 }, 546, true]);
  /* one more pair on the two lamps, and most of the house is dark */
  const [a, b] = PAPER.flatMap((v, x) => v === EMPTY ? [x] : []), full = [...PAPER]; full[a] = b; full[b] = a; eq([count(full).pieces, 546 - h.lit(full)], [38, 396]); eq(h.partners([...PAPER], a), []);
  /* the board of Chen and Chen: no lamp, and every window lit */
  eq([count(SIXTEEN), g.lit(SIXTEEN), g.all(SIXTEEN)], [{ dots: 22, pairs: 21, lamps: 0, pieces: 43 }, 720, true]); const M = new H.Moves(g, SIXTEEN); let awake = 0; for (const s of M.stages) { awake += s.pairs.length; eq(s.left, 64 - 3 * awake); } eq([awake, M.asleep.length], [21, 0]);
  /* what still moves there: two squares of one row, which are a pair, up and down together */
  const F = M.allow(Float64Array.from({ length: 64 }, (_, c) => Math.sin(c * c + 1)), () => 1), live = [...F.keys()].filter(c => Math.abs(F[c]) > 1e-9); eq([live.length, SIXTEEN[live[0]], live[0] >> 2], [2, live[1], live[1] >> 2]); assert(Math.abs(F[live[0]] - F[live[1]]) < 1e-9);
  /* twenty dots at most: every way to fill a row, with every set of twos that are used up */
  let best = new Map([[0, 0]]); for (let i = 0; i < 14; i++) { const next = new Map(); for (const [s, v] of best) for (let r = 0; r < 16; r++) { let t = s, ok = true, n = 0; for (let c = 0; c < 4; c++) n += r >> c & 1; H.TWO.forEach(([p, q], k) => { if (r >> p & r >> q & 1) { if (t >> k & 1) ok = false; t |= 1 << k; } }); if (ok && !(next.get(t) >= v + n)) next.set(t, v + n); } best = next; } eq(Math.max(...best.values()), 20);
  /* a complete board for every way to spread the eight single dots over the columns */
  const parts = (n, k, top) => k === 1 ? n <= top ? [[n]] : [] : Array.from({ length: Math.min(n, top) + 1 }, (_, x) => x).flatMap(x => parts(n - x, k - 1, x).map(p => [x, ...p])); eq(Object.keys(H.BOARDS).sort(), parts(8, 4, 8).map(p => p.join('')).sort()); for (const [k, s] of Object.entries(H.BOARDS)) { const w = read([...s.replace(/ /g, '')].join(' ')); eq([count(w).pieces, count(w).lamps, h.all(w)], [37, 2, true], k); eq([0, 1, 2, 3].map(c => { let n = 0; for (let i = 6; i < 14; i++) n += w[4 * i + c] === DOT; return n; }).join(''), k); }
  done('the house: 37 pieces with every window lit, 396 dark with one more, 720 lit without a lamp, and a complete board for each of the 15 kinds of dots');
}

/* the race: colours and scores from the definitions, the two halves of the proof, and the table of the paper */
{
  const R = require(at('assets/race-core.js')); let a = 0, t = 0;
  for (let n = 1; n <= R.LIM; n++) {
    const d = n <= 3000 ? R.divisors(n).length : R.tau[n]; assert.strictEqual(R.tau[n], d); let both = 0; for (let k = 2; k <= d; k++) if (d % k === 0 && n % k === 0) both++;
    if (n % d === 0) t++; if (!both) a++; assert.strictEqual(R.T[n], t); assert.strictEqual(R.A[n], a); if (n > 3) assert(t < a, 'gold is not behind at ' + n);
    if (R.gold[n]) assert(R.room(n), 'gold outside its room: ' + n); if (R.sure(n)) assert(R.blue[n], 'not blue: ' + n); assert(t <= R.roof(n) && a >= R.floor(n), 'the bounds fail at ' + n); if (n >= R.FROM) assert(R.floor(n) > R.roof(n), 'no gap at ' + n);
  }
  assert.deepStrictEqual([7, 11, 17, 55, 227, 441].map(n => R.T[n]), [2, 4, 5, 9, 27, 45]); assert.deepStrictEqual([4, 8, 12, 18, 56, 228].map(n => R.A[n]), [3, 5, 6, 10, 28, 108]); assert(R.T[2] > R.A[2] && R.T[3] === R.A[3]);
  done('the race up to 10,000: blue is ahead from 4 on, both bounds hold, and the counts are those of the paper');
}

/* the limit shape of the largest reduced body, drawn as an object: a hexagon of width 1 cut by a unit circle around a corner */
{
  let s = 0; const N = 2000, h = 1 / N, hex = (x, y) => Math.abs(y) <= .5 && Math.abs(x - Math.sqrt(1 / 3)) + Math.abs(y) / Math.sqrt(3) <= Math.sqrt(1 / 3); for (let i = 0; i < N * 1.2; i++) for (let j = 0; j < N; j++) { const x = (i + .5) * h, y = (j + .5) * h - .5; if (hex(x, y) && x * x + y * y <= 1) s++; }
  assert(Math.abs(s * h * h - (Math.PI + Math.sqrt(3)) / 6) < 1e-4); done('the limit shape has area (pi + sqrt 3)/6');
}

{
  /* the search. rule: search-reason */
  /* names with and without accents, who solved it, slips of the pen, references, and the reason for each card */
  const F = require(at('assets/find.js')), T = JSON.parse(fs.readFileSync(at('assets/texts.json'), 'utf8')), ix = F.index(T), q = s => F.query(ix, s), top = (s, d) => assert(q(s).list.slice(0, 3).includes(d), `"${s}" does not find ${d}`);
  for (const [s, d] of [['erdos 727', 'erdos_0727'], ['Bolmarcich', 'hardy_finite_interval'], ['bolmarchic', 'hardy_finite_interval'], ['oneill', 'oneill_spiro_s3'], ["O'Neill", 'oneill_spiro_s3'], ['neill spiro', 'oneill_spiro_s3'], ['zelinsky 56', 'zelinsky_anti_tau'], ['2306.08172', 'hardy_finite_interval'], ['ackermans', 'hardy_finite_interval'], ['sum-dominant', 'mstd_interior_blocks'], ['"reduced body"', 'reduced_body_max_area'], ['golden ratio', 'bras_amoros_even_gap_growth']]) top(s, d);
  const mine = q('alex lidon murcia'); assert.deepStrictEqual(mine.list.slice().sort(), Object.keys(T).filter(d => T[d].author === 'Álex Lidón Murcia').sort()); assert(q('gadjev').list.length && q('gadjev').list.every(d => JSON.stringify(T[d]).includes('Gadjev')) && !q('xyzzyq').list.length && q('hardy xyzzyq').some && q('...') === null);
  assert(F.why(ix, q('ackermans'), 'hardy_finite_interval', T.hardy_finite_interval.q)[1].includes('Ackermans'));
  { let n = 0; for (const s in T) if (T[s].ref) for (const r of T[s].ref.split(', ')) { const w = F.words(r).find(w => !/^\d$/.test(w)), x = w && F.query(ix, w), y = x && x.list.includes(s) && F.why(ix, x, s, ''); if (y && y[0] === 'Reference') { n++; assert(F.words(y[1]).some(v => x.found.has(v)) && T[s].ref.split(', ').includes(y[1]), `${s}: the reference that was found is not shown: ${y[1]}`); } } assert(n > 0, 'no reference is ever the reason of a result'); } assert.strictEqual(F.why(ix, q('hardy'), 'hardy_finite_interval', T.hardy_finite_interval.q), null);
  const first = 1 + Math.ceil(Object.keys(T).length / 100); /* its own title brings a problem to the first two of a hundred */ for (const d in T) { assert(q(T[d].title).list.slice(0, first).includes(d), 'its own title does not find ' + d); for (const f in T[d]) assert(!/[$\\]|<\/?(p|a|em|span|strong|code|li|m[a-z]+)( [a-z]+=|>)/.test(T[d][f]), `raw code in ${d}, ${f}`); } done(`search: ${ix.V.size} words, every title finds its problem`);
}
console.log('all checks passed');
