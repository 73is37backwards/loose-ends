/* The search of the catalogue. Find.index(texts) reads { slug: { field: text } }; Find.query(index, 'words') gives the problems in order,
   the words of the texts that were found, and why each problem is there. No page is needed: tests/check.js runs it on its own. */
(function (root) {
  'use strict';
  /* where a word is found says how much it counts. The names are shown on the cards */
  const FIELD = { q: [10, ''], title: [9, 'Full name'], who: [9, 'Posed by'], author: [9, 'Result by'], field: [6, 'Field'], year: [6, ''], ref: [6, 'Reference'], id: [3, ''], outcome: [5, ''], answer: [5, 'Answer'], result: [5, 'Result'], source: [4, 'Source'], level: [3, 'Proof'], st: [2.5, 'Statement'], prior: [2.5, 'Prior work'], ver: [1, 'Verification'] };
  const NAMES = Object.keys(FIELD), STRONG = new Set(['q', 'title', 'who', 'author', 'field', 'year', 'ref', 'id', 'outcome', 'answer', 'result']);
  const STOP = new Set('a an and are as at be by can do does for from how if in is it its of on or problem problems that the their there this to was what when which who with'.split(' '));
  /* letters without accents, one for one, so that a place in the folded text is the same place in the text */
  const ODD = { ø: 'o', ł: 'l', đ: 'd', ß: 's', æ: 'a', œ: 'o', ı: 'i' }, fold = s => Array.from({ length: s.length }, (_, i) => { const c = s[i].toLowerCase(); return ODD[c] || (c > '~' ? c.normalize('NFD')[0] : c[0]); }).join('');
  /* O’Neill is one word, “oneill”, and Hardy’s is “hardy” */
  const WORD = /[\p{L}\p{N}]+(?:['’][\p{L}\p{N}]+)*/gu, key = w => w.replace(/['’]s$/, '').replace(/['’]/g, ''), words = s => (fold(s).match(WORD) || []).map(key);
  function index(texts) {
    const V = new Map(), docs = Object.keys(texts), flat = {};
    for (const d of docs) { flat[d] = {}; for (const f of NAMES) { const t = (texts[d][f] || '').normalize('NFC'); if (!t) continue; flat[d][f] = [t, fold(t)]; for (const w of new Set(words(t))) { let m = V.get(w); if (!m) V.set(w, m = new Map()); (m.get(d) || m.set(d, []).get(d)).push(f); } } }
    return { V, docs, flat };
  }
  /* how many letters are wrong, missing, added or swapped with their neighbour; stops above `most` */
  function far(a, b, most) {
    if (Math.abs(a.length - b.length) > most) return 9; let p = [], q = Array.from({ length: b.length + 1 }, (_, i) => i);
    for (let i = 1; i <= a.length; i++) { const r = [i]; let low = i; for (let j = 1; j <= b.length; j++) { r[j] = Math.min(q[j] + 1, r[j - 1] + 1, q[j - 1] + (a[i - 1] !== b[j - 1])); if (i > 1 && j > 1 && a[i - 1] === b[j - 2] && a[i - 2] === b[j - 1]) r[j] = Math.min(r[j], p[j - 2] + 1); low = Math.min(low, r[j]); } if (low > most) return 9; p = q; q = r; }
    return q[b.length];
  }
  /* one word of the question: { doc: [points, field] } and the words of the texts that answer it */
  function look({ V }, t) {
    const got = new Map(), found = new Set(), num = /^\d+$/.test(t), one = new Set([t, ...(t.length > 3 && !num ? [t.replace(/ies$/, 'y'), t.replace(/s$/, ''), t.replace(/es$/, '')] : [])]);
    const take = (w, m, k, all) => { for (const [d, F] of m) for (const f of F) { if (!all && !STRONG.has(f)) continue; const s = FIELD[f][0] * k, o = got.get(d); found.add(w); if (!o) got.set(d, [s, f]); else if (s > o[0]) got.set(d, [s + o[0] * .1, f]); else o[0] += s * .1; } };
    for (const [w, m] of V) { if (w === t) take(w, m, 1, true); else if (one.has(w)) take(w, m, .9, true); else if (w.startsWith(t)) { if (!num || t.length > 2) take(w, m, .7, t.length > 2); } else if (t.length > 3 && !num && w.includes(t)) take(w, m, .4, false); }
    if (got.size || t.length < 4 || num) return { got, found };
    let best = t.length > 7 ? 2 : 1, L = []; for (const w of V.keys()) { if (w.length < 4 || /^\d/.test(w)) continue; const n = Math.min(far(t, w, best), w.length > t.length ? far(t, w.slice(0, t.length), best) + .5 : 9); if (n < best) { best = n; L = [w]; } else if (n === best) L.push(w); }
    for (const w of L) take(w, V.get(w), .6, true); return { got, found, meant: L };
  }
  function query(ix, text) {
    const exact = []; text = text.normalize('NFC').replace(/["“”]([^"“”]+)["“”]/g, (_, p) => { const w = words(p); if (w.length > 1) exact.push(w); return ' ' + p + ' '; });
    let T = [...new Set(words(text))]; if (!T.length) return null; const rest = T.filter(t => !STOP.has(t)); if (rest.length) T = rest;
    const N = ix.docs.length, R = T.map(t => { const r = look(ix, t); return { t, ...r, rare: Math.log(1 + N / Math.max(1, r.got.size)) }; }), row = words(text).join(' ');
    let out = ix.docs.map(d => { const H = R.filter(r => r.got.has(d)), F = ix.flat[d]; let score = H.reduce((s, r) => s + r.got.get(d)[0] * r.rare, 0); if (T.length > 1) for (const f of ['q', 'title', 'who', 'answer', 'result']) if (F[f] && words(F[f][0]).join(' ').includes(row)) score += FIELD[f][0] * 2; return { d, n: H.length, w: H.reduce((s, r) => s + r.rare, 0), score, H }; }).filter(x => x.n);
    if (exact.length) out = out.filter(x => exact.every(p => Object.values(ix.flat[x.d]).some(([t]) => ` ${words(t).join(' ')} `.includes(` ${p.join(' ')} `))));
    let some = false; const all = out.filter(x => x.n === T.length); if (all.length) out = all; else if (out.length) { some = true; const top = Math.max(...out.map(x => x.w)); out = out.filter(x => x.w > top - 1e-9); }
    out.sort((a, b) => b.score - a.score); const meant = R.filter(r => r.meant && r.meant.length).map(r => [r.t, spell(ix, r.meant[0])]);
    return { list: out.map(x => x.d), score: new Map(out.map(x => [x.d, x.score])), some, meant, found: new Set(R.flatMap(r => [...r.found])), R };
  }
  /* a word as the texts write it, with its accents and capitals */
  function spell({ V, flat }, w) { const [d, [f]] = V.get(w).entries().next().value, [t, s] = flat[d][f]; for (const m of s.matchAll(WORD)) if (key(m[0]) === w) return t.slice(m.index, m.index + m[0].length).replace(/['’]s$/, ''); /* untested: every word of the index comes from a text */ return w; }
  /* what the card does not show: the rarest word that is missing from `seen`, with the text around it */
  function why(ix, res, d, seen) {
    const S = new Set(words(seen)), miss = res.R.filter(r => r.got.has(d) && ![...r.found].some(w => S.has(w))).sort((a, b) => b.rare - a.rare)[0]; if (!miss) return null;
    const f = miss.got.get(d)[1], name = FIELD[f][1], [t, s] = ix.flat[d][f]; if (!name) return null; if (f === 'ref') return [name, t.split(', ').find(x => words(x).some(w => miss.found.has(w)))]; if (t.length < 90) return [name, t];
    let at = 0; for (const m of s.matchAll(WORD)) if (miss.found.has(key(m[0]))) { at = m.index; break; }
    let a = Math.max(0, at - 36); if (a) a = t.indexOf(' ', a) + 1; if (a > at) a = at; let b = Math.min(t.length, a + 84 - name.length); if (b < t.length) b = t.lastIndexOf(' ', b); return [name, (a ? '… ' : '') + t.slice(a, b).trim() + (b < t.length ? ' …' : '')];
  }
  root.Find = { index, query, why, words, key, fold, far, WORD }; if (typeof module === 'object') module.exports = root.Find;
})(typeof window === 'object' ? window : globalThis);
