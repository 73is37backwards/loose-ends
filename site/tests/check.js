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

/* Lean line numbers quoted by the pages */
for (const [js, lean] of [['assets/home.js', 'problems/oneill_spiro_s3/lean/main.lean'], ['assets/circle.js', 'problems/dfpp_nearly_ramsey_triangles/lean/main.lean'], ['assets/race.js', 'problems/zelinsky_anti_tau/lean/ZelinskyComplete.lean']]) {
  const src = fs.readFileSync(root(lean), 'utf8').split('\n'), txt = fs.readFileSync(at(js), 'utf8');
  const refs = js === 'assets/home.js' ? [...txt.match(/LEAN = \{([^}]*)\}/)[1].matchAll(/(\w+): (\d+)/g)].map(m => [m[1], +m[2]])
    : [...txt.matchAll(/\.lean#L(\d+)/g)].map(m => [js === 'assets/race.js' ? 'conjecture56' : 'conjecture41', +m[1]]);
  assert(refs.length, 'no Lean links in ' + js);
  for (const [name, line] of refs) assert(new RegExp(`theorem ${name}\\b`).test(src[line - 1]), `${name} is not on line ${line} of ${lean}`);
  done(`${refs.length} Lean links of ${js} point at their theorems`);
}
{
  /* the search: names with and without accents, who solved it, slips of the pen, references, and the reason for each card */
  const F = require(at('assets/find.js')), T = JSON.parse(fs.readFileSync(at('assets/texts.json'), 'utf8')), ix = F.index(T), q = s => F.query(ix, s), top = (s, d) => assert(q(s).list.slice(0, 3).includes(d), `"${s}" does not find ${d}`);
  for (const [s, d] of [['erdos 727', 'erdos_0727'], ['Bolmarcich', 'hardy_finite_interval'], ['bolmarchic', 'hardy_finite_interval'], ['oneill', 'oneill_spiro_s3'], ["O'Neill", 'oneill_spiro_s3'], ['neill spiro', 'oneill_spiro_s3'], ['zelinsky 56', 'zelinsky_anti_tau'], ['2306.08172', 'hardy_finite_interval'], ['ackermans', 'hardy_finite_interval'], ['sum-dominant', 'mstd_interior_blocks'], ['"reduced body"', 'reduced_body_max_area'], ['golden ratio', 'bras_amoros_even_gap_growth']]) top(s, d);
  const mine = q('alex lidon murcia'); assert.deepStrictEqual(mine.list.slice().sort(), Object.keys(T).filter(d => T[d].author === 'Álex Lidón Murcia').sort()); assert(q('gadjev').list.length < 4 && !q('xyzzyq').list.length && q('hardy xyzzyq').some && q('...') === null);
  assert(F.why(ix, q('ackermans'), 'hardy_finite_interval', T.hardy_finite_interval.q)[1].includes('Ackermans')); assert.strictEqual(F.why(ix, q('hardy'), 'hardy_finite_interval', T.hardy_finite_interval.q), null);
  for (const d in T) { assert(q(T[d].title).list.slice(0, 2).includes(d), 'its own title does not find ' + d); for (const f in T[d]) assert(!/[$\\]|<\/?(p|a|em|span|strong|code|li|m[a-z]+)( [a-z]+=|>)/.test(T[d][f]), `raw code in ${d}, ${f}`); } done(`search: ${ix.V.size} words, every title finds its problem`);
}
console.log('all checks passed');
