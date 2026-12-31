/* node site/tests/check.js : checks the mathematics the pages show. Expected last line: "all checks passed". */
'use strict';
const fs = require('fs'), path = require('path'), assert = require('assert');
const at = p => path.join(__dirname, '..', p);
const C = require(at('assets/circle-core.js'));
const done = m => console.log('ok  ' + m);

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
