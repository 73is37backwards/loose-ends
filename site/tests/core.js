/* node site/tests/core.js : the mathematics and the search once more, written here in the slowest and plainest way, and compared with the code of the pages
   on small cases. check.js asks whether the results are right; this asks whether every line does what it says. mutants.py proves that it does. */
const path = require('path'), assert = require('assert'), at = p => path.join(__dirname, '../assets', p), eq = assert.deepStrictEqual, done = s => console.log('ok ', s);
const C = require(at('circle-core.js')), F = require(at('find.js')), Y = require(at('layers.js'));
let sd = 5; const rnd = n => (sd = sd * 16807 % 2147483647) % n, pick = L => L[rnd(L.length)];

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

/* ---- the picture of a whole proof: rows, lanes and threads. rule: whole-tree, one-curve ---- */
{
  const fs = require('fs'), dir = at('t'), look = (name, pieces, top, uses, few) => {
    const no = why => assert.fail(`${name}: ${why}`), { row, rows, crossings, x, lanes } = Y.layers(pieces, top, uses), places = Array.from({ length: rows }, () => []), ropes = [], tied = pieces.filter(i => !uses(i).length);
    eq([row.size, x.size, row.get(top), Math.max(...row.values()) + 1], [pieces.length, pieces.length, 0, rows], name); for (const i of pieces) { places[row.get(i)].push([x.get(i), 1.2, 'p' + i]); if (i !== top && !row.get(i)) no('a piece is in the row of the result'); }
    /* a thread goes up, one row after the other, and its lane is its own or the trunk of the piece that it leads to */
    for (const i of pieces) for (const c of uses(i).length ? uses(i) : [null]) { const L = lanes.get(i + ',' + (c ?? '')), end = c === null ? rows + 1 : row.get(c); eq(L.length, end - row.get(i) - 1, name + ': the rows of a thread'); L.forEach((v, k) => { const r = row.get(i) + 1 + k; if (r < rows) places[r].push([v, c === null ? .25 : .5, c === null ? 'b' + i : 'c' + c]); }); ropes.push([row.get(i), [x.get(i), ...L, ...(c === null ? [] : [x.get(c)])]]); }
    for (const [r, L] of places.entries()) { const seen = new Map(); for (const [v, w, k] of L) { if (seen.has(k) && Math.abs(seen.get(k)[0] - v) > 1e-9) no('a trunk is in two places'); seen.set(k, [v, w]); } const S = [...seen.values()].sort((a, b) => a[0] - b[0]); S.forEach(([v, w], k) => { if (k && v - S[k - 1][0] < (w + S[k - 1][1]) / 2 - 1e-9) no('something lies over something else in row ' + r); }); }
    /* the crossings, counted pair by pair */
    if (few) { const E = Array.from({ length: rows }, () => new Map()); for (const [r, P] of ropes) P.forEach((v, k) => { if (k && r + k <= rows) E[r + k - 1].set(P[k - 1].toFixed(6) + ' ' + v.toFixed(6), [P[k - 1], v]); }); let n = 0; for (const M of E) { const L = [...M.values()]; for (let a = 0; a < L.length; a++) for (let b = 0; b < a; b++) n += (L[a][0] - L[b][0]) * (L[a][1] - L[b][1]) < -1e-9; } eq(n, crossings, name + ': crossings'); }
    return { crossings, plumb: tied.filter(i => new Set([x.get(i), ...lanes.get(i + ',')].map(v => v.toFixed(6))).size === 1).length / (tied.length || 1), row, x };
  };
  /* a tree crosses nothing and its threads to the bar are plumb; so is a diamond; two that need the same two cross once */
  const T = [[1, 2], [3, 4], [5], [], [], []]; { const r = look('a tree', [0, 1, 2, 3, 4, 5], 0, i => T[i], true); eq([r.crossings, r.plumb], [0, 1]); }
  { const D = [[1, 2], [3], [3], []], r = look('a diamond', [0, 1, 2, 3], 0, i => D[i], true); eq([r.crossings, r.x.get(0).toFixed(3) === r.x.get(3).toFixed(3)], [0, true]); } { const K = [[1, 2], [3, 4], [3, 4], [], []]; eq(look('two and two', [0, 1, 2, 3, 4], 0, i => K[i], true).crossings, 1); }
  /* Looking down as well as up lets this shared pair of dependencies pass the longer branch without crossings. */
  { const D = [[1, 3, 4], [2, 3, 4], [], [], []]; eq(look('alternating sweeps', [0, 1, 3, 4, 2], 0, i => D[i], true).crossings, 0); }
  /* A longer branch shares two dependencies: adjacent swaps must improve, not reverse, the crossing count. */
  { const D = [[1, 3, 4], [2, 3, 4], [3], [4], []]; eq(look('shared dependency ordering', [0, 1, 3, 4, 2], 0, i => D[i], true).crossings, 0); }
  /* A row's ordering must be a well-formed comparator, even at tied barycentres. A crossing-free chain need not enter a sweep at all. */
  { const vm = require('vm'), module = { exports: {} }, stats = { sorts: 0, bad: 0 }, box = vm.createContext({ module, stats });
    vm.runInContext(`const sort = Array.prototype.sort; Array.prototype.sort = function(compare) {
      stats.sorts++;
      if (compare) for (let i = 0; i < this.length; i++) for (let j = i; j < this.length; j++) {
        if (Math.sign(compare(this[i], this[j])) !== -Math.sign(compare(this[j], this[i]))) stats.bad++;
      }
      return sort.call(this, compare);
    }`, box);
    vm.runInContext(fs.readFileSync(at('layers.js'), 'utf8'), box);
    const D = [[1], [2], []]; eq(module.exports.layers([0, 1, 2], 0, i => D[i]).crossings, 0);
    eq(stats.sorts, 3, 'a crossing-free chain should only count its three row transitions');
    const K = [[1, 2], [3, 4], [3, 4], [], []]; stats.sorts = 0; eq(module.exports.layers([0, 1, 2, 3, 4], 0, i => K[i]).crossings, 1);
    eq(stats.sorts, 5 + 6 * (3 + 5), 'the unavoidable crossing should stop after six idle sweeps');
    eq(stats.bad, 0, 'row ordering is not antisymmetric on tied keys');
  }
  /* A branching top has two immediate threads of equal unit weight, against the .06 pull towards the middle. */
  { const D = [[1, 4], [2, 3], [], [], []], { row, x } = Y.layers([0, 1, 4, 2, 3], 0, i => D[i]), sum = x.get(1) + x.get(4);
    eq([row.get(1), row.get(4)], [1, 1]); assert(Math.abs(sum) > .1, 'the branching test must have a nontrivial pull');
    assert(Math.abs(x.get(0) * 2.06 - sum) < 1e-8, 'a branching thread has the wrong pull');
  }
  /* An isolated top follows its one-to-one thread with weight 3, against the .06 pull towards the middle. */
  { const D = [[1], [2, 3], [3, 4], [], []], { x } = Y.layers([0, 1, 2, 3, 4], 0, i => D[i]);
    assert(Math.abs(x.get(1)) > .1, 'the test must have a nontrivial pull');
    assert(Math.abs(x.get(0) * 3.06 - x.get(1) * 3) < 1e-8, 'a one-to-one thread has the wrong pull');
  }
  /* The equally spaced branches of a symmetric root stay centred. */
  { const D = [[1, 2], [], []], { x } = Y.layers([0, 1, 2], 0, i => D[i]);
    assert(Math.abs(x.get(1) + x.get(2)) < 1e-8 && Math.abs(x.get(0)) < 1e-8, 'a symmetric proof has shifted away from the centre');
  }
  /* A split trunk is pulled by a lane with weight 8 and by its three attached pieces with weight 1 each. */
  { const D = [[1, 7, 9, 11], [2, 6, 7, 8, 9], [3, 6, 7, 9, 11], [4, 5, 7, 10, 11], [7, 9, 10], [6, 7, 9], [8], [8, 11], [9], [10], [11], []],
      { row, x, lanes } = Y.layers([0, 1, 7, 9, 11, 2, 6, 8, 10, 3, 4, 5], 0, i => D[i]), chain = lanes.get('0,9'), u = chain[3], v = chain[4];
    eq([row.get(4), row.get(5), row.get(9), chain.length], [4, 4, 7, 6]);
    eq([chain[5], lanes.get('4,9')[0], lanes.get('5,9')[0]], [v, v, v]);
    assert(Math.abs(v - u) > .1 && Math.abs(11.06 * v - 8 * u - x.get(4) - x.get(5) - x.get(9)) < 1e-8, 'a split trunk has the wrong pull');
  }
  /* A stiff rod must not pull itself: after relaxation, this free leaf balances its one incoming thread and the central force. */
  { const D = [[1, 2], [], [3], [4], [5], []], { x } = Y.layers([0, 1, 2, 3, 4, 5], 0, i => D[i]);
    assert(x.get(5) > .1 && Math.abs(x.get(5) * 3.06 - x.get(4) * 3) < 1e-8, 'a free leaf did not reach equilibrium');
  }
  /* Every free rod in a chain must be visited in every relaxation sweep, including the two ends. */
  { const vm = require('vm'), writes = [], order = [];
    class Tracked extends Float64Array {
      constructor(...args) { super(...args); const count = Array(this.length).fill(0); writes.push(count); const steps = []; order.push(steps);
        return new Proxy(this, { get(t, k) { const v = Reflect.get(t, k, t); return typeof v === 'function' ? v.bind(t) : v; },
          set(t, k, v) { if (typeof k === 'string' && /^\d+$/.test(k)) { count[Number(k)]++; steps.push(Number(k)); } return Reflect.set(t, k, v, t); } });
      }
    }
    const module = { exports: {} }; vm.runInNewContext(fs.readFileSync(at('layers.js'), 'utf8'), { module, Float64Array: Tracked });
    const D = [[1], [2], []]; module.exports.layers([0, 1, 2], 0, i => D[i]);
    const [a, b, c, sleeve] = writes.at(-2); // x, just before far; three free rods and the tied sleeve
    assert(a > sleeve && a === b && b === c, 'a free rod is skipped by the relaxation');
    const sweeps = order.at(-2).slice(3, -4); // the three initial positions and final four rod copies are outside relaxation
    assert(sweeps.length > 3 && sweeps.length % 3 === 0);
    for (let k = 0; k < sweeps.length; k += 3) eq(sweeps.slice(k, k + 3), k % 6 ? [2, 1, 0] : [0, 1, 2], 'relaxation sweeps must alternate direction');
  }
  eq(look('a single piece', [7], 7, () => [], true).crossings, 0); /* long threads to one piece run in one trunk */ { const L = [[1, 4], [2, 4], [3, 4], [4], []], { lanes } = Y.layers([0, 1, 2, 3, 4], 0, i => L[i]); eq([lanes.get('0,4').slice(1), lanes.get('0,4').slice(2)], [lanes.get('1,4'), lanes.get('2,4')]); }
  for (let k = 0; k < 60; k++) { const n = 4 + rnd(26), U = Array.from({ length: n }, (_, i) => Array.from({ length: n - i - 1 }, (_, j) => i + 1 + j).filter(() => rnd(n) < 2)), seen = new Set([0]); for (const i of seen) for (const c of U[i]) seen.add(c); look('by chance ' + k, [...seen], 0, i => U[i], true); }
  /* and every proof there is */
  let least = 1; if (fs.existsSync(dir)) for (const f of fs.readdirSync(dir).filter(f => f.endsWith('.json'))) { const D = JSON.parse(fs.readFileSync(path.join(dir, f), 'utf8')), A = D.all; if (!A || !D.heads) continue; const top = D.heads.length > 1 ? A.length : D.heads[0], uses = i => i === A.length ? D.heads : A[i].u, seen = new Set([top]); for (const i of seen) for (const c of uses(i)) seen.add(c); least = Math.min(least, look(f, [...seen], top, uses, false).plumb); }
  if (!fs.existsSync(dir) || !fs.readdirSync(dir).some(f => f.endsWith('.json'))) assert.fail('no proof was looked at: run python3 site/build.py first'); if (least < .6) assert.fail('threads to the bar are bent: only ' + least + ' are plumb');
  /* places that are too near: against every small change of them. What has room enough stays */
  /* what cannot be avoided is counted, down to the last row */ { const K = [[1, 2], [3, 4], [3, 4], [], []]; eq(Y.layers([0, 1, 2, 3, 4], 0, i => K[i]).crossings, 1); }
  /* the shape of a thread, by its numbers: it leans where it leaves a piece, and is straight in a lane and at an end that is tied */ { const L = []; Y.through([[0, 100], [100, 0]], (...a) => L.push(a.map(Math.round))); Y.through([[0, 100], [100, 0]], (...a) => L.push(a.map(Math.round)), true); Y.through([[0, 200], [100, 100], [0, 0]], (...a) => L.push(a.map(Math.round))); eq(L, [[0, 100, 28, 58, 72, 42, 100, 0], [0, 100, 28, 58, 100, 50, 100, 0], [0, 200, 28, 158, 100, 150, 100, 100], [100, 100, 100, 50, 28, 42, 0, 0]]); }
  eq(Y.spread([1, 5, 9], 2, 0, 10), [1, 5, 9]); eq(Y.spread([4], 2, 0, 10), [4]); eq(Y.spread([3, 3, 3], 9, 0, 10), [0, 5, 10]); eq(Y.spread([4, 4, 4], 9, 3, 5), [3, 4, 5]);
  for (let k = 0; k < 300; k++) { const n = 2 + rnd(7), d = .5 + rnd(9) / 6, X = Array.from({ length: n }, () => rnd(100) / 10).sort((a, b) => a - b), S = Y.spread(X, d, 0, 10), e = Math.min(d, 10 / (n - 1)), fits = L => L.every((x, i) => x >= -1e-9 && x <= 10 + 1e-9 && (!i || x - L[i - 1] >= e - 1e-9)), cost = L => L.reduce((s, x, i) => s + (x - X[i]) ** 2, 0); assert(fits(S), 'too near'); for (let q = 0; q < 200; q++) { const a = rnd(n), b = a + rnd(n - a), m = (rnd(2) ? 1 : -1) * .01, M = S.map((x, i) => i >= a && i <= b ? x + m : x); if (fits(M)) assert(cost(M) > cost(S) - 1e-9, 'moved more than has to be'); } }
  /* a thread through its places: whole, without a step or a corner, always upwards; a straight run is one part */
  for (const [P, tied] of [[[[0, 9], [0, 6], [0, 3], [5, 0]]], [[[0, 9], [4, 6], [4, 3], [1, 0]]], [[[2, 5], [2, 0]], true], [[[1, 9], [3, 5], [3, 1]], true]]) { const L = []; Y.through(P, (...a) => L.push(a), tied); eq([L[0].slice(0, 2), L.at(-1).slice(6)], [P[0], P.at(-1)]); L.forEach((c, k) => { assert(c[1] > c[3] && c[3] >= c[5] && c[5] > c[7], 'a thread turns back'); if (!k) return; const o = L[k - 1]; eq(c.slice(0, 2), o.slice(6)); assert(Math.abs(c[2] - c[0]) < 1e-9 && Math.abs(o[6] - o[4]) < 1e-9, 'a thread has a corner'); }); } { let n = 0; Y.through([[0, 9], [0, 6], [0, 3], [0, 0]], () => n++); eq(n, 1); n = 0; Y.through([[2, 9], [2, 6], [2, 3], [2, 0]], () => n++); eq(n, 1); }
  /* A free end bends into its destination; a tied end and an intermediate join have a vertical tangent. */
  for (const tied of [false, true]) {
    const L = []; Y.through([[0, 10], [4, 5], [8, 0]], (...a) => L.push(a), tied);
    eq(L.length, 2); eq(L[0].slice(4, 6), [4, 7.5]);
    assert(Math.abs(L[1][5] - (tied ? 2.5 : 2.1)) < 1e-12, 'the end tangent has the wrong height');
    assert(Math.abs(L[1][4] - (tied ? 8 : 6.88)) < 1e-12, 'the end tangent has the wrong direction');
  }
  done('the whole proof: rows, lanes, trunks, crossings and threads');
}

/* ---- the challenge of the gramophone: each triangle has a way out, and a hand that almost finds it is helped the last hair and no more. rule: way-out ---- */
{
  global.window = { Circle: C }; require(at('thread/core.js')); const D = window.Disc, L = N => N.map(n => n / D.G), sum = (p, N) => D.read(p, L(N)).sum, R = () => rnd(1e6) / 1e6;
  eq(D.DUELS.length, 7); let wild = 0; for (const N of [...D.DUELS, ...Array.from({ length: 60 }, () => D.wild(R))]) {
    assert(N[0] < N[1] && N[1] < N[2] && N[2] < D.G, 'needles out of order'); const best = D.solve(N); assert(sum(best, N) < 1e-9, `no way out for ${N}`); wild++;
    /* the same disc, painted by a hand that misses by a hundredth of a turn */
    const shaky = { c: best.c, cuts: best.cuts.map(x => x + (R() - .5) * .02).sort((a, b) => a - b) }; if (shaky.cuts[0] < 0) continue; const mended = D.ease(N, shaky); if (D.DUELS.includes(N)) assert(sum(mended, N) < 1e-6, `not mended for ${N}`);
    assert(mended === shaky || mended.cuts.length === shaky.cuts.length && mended.cuts.every(x => shaky.cuts.some(y => Math.abs(D.near(x - y)) < .0201)), 'mended too far');
  }
  /* a disc that is far from the answer stays as it was painted */ eq(D.ease(D.DUELS[6], D.START), D.START);
  /* whoever comes near is shown the answer, but nobody begins near it, whatever disc the triangle before has left */
  for (const N of D.DUELS) { const q = D.solve(N), far = { c: q.c, cuts: q.cuts.map((x, i) => x + (i % 2 ? .006 : .02)) }; assert(D.almost(N, far), `not near for ${N}`); assert(!D.almost(N, D.plain(0)), 'one colour is near'); for (const M of [...D.DUELS, D.wild(R)]) { const p = D.fresh(N, D.solve(M)); assert(!D.almost(N, p) && sum(p, N) >= .15, `${N} begins near its answer after ${M}`); } } done(`${wild} triangles with a way out`);
  /* the keys of the tray: the known shapes, a pair face to face, and where the needles agree most and least with a disc, against thousands of places taken by chance. rule: keys */
  const K = N => D.kind(N), inOrder = (A, B) => { const f = N => { const o = [0, 1, 2].sort((i, j) => N[i] - N[j]); return ((o.indexOf(1) - o.indexOf(0) + 3) % 3); }; return f(A) === f(B); }; let sought = 0;
  for (let k = 0; k < 12; k++) {
    const N = D.wild(R); for (const r of [[1, 2, 4], [1, 2, 5], [1, 2, 9], [2, 3, 7]]) { const M = D.shape(N, r); eq(K(M).replace(/ /g, ''), r.join(':')); assert(inOrder(N, M), 'a needle has passed through another'); } const F = D.facing(N); assert(K(F) === 'd' && Math.min(...D.gaps(F)) >= D.LEAST && inOrder(N, F), `not face to face: ${F}`);
    const cuts = Array.from({ length: 2 + 2 * (k % 6) }, R).sort((a, b) => a - b), p = k ? { c: k & 1, cuts } : D.plain(1); for (const way of [1, -1]) { const M = D.seek(N, p, way), v = sum(p, M); assert(Math.min(...D.gaps(M)) >= D.LEAST && inOrder(N, M), 'needles too near or out of order'); for (let i = 0; i < 1500; i++) { const a = D.LEAST + rnd(D.G - 3 * D.LEAST + 1), b = D.LEAST + rnd(D.G - 2 * D.LEAST - a + 1); assert(way * (sum(p, [0, a, a + b]) - v) < 1e-9, `there is a better place than ${M}`); } sought++; }
  } done(`${sought} searches of the tray`);
}
