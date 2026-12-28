/* The pieces of a proof as text: what each one says in Lean, where a name leads, and the line of its file. Read from assets/t/, which build.py writes from the Lean files. */
(function (root) {
  'use strict';
  const make = (tag, cls, text) => { const e = document.createElement(tag); if (cls) e.className = cls; if (text !== undefined) e.textContent = text; return e; };
  const short = n => n.split('.').pop(), get = async url => { const r = await fetch(url); if (!r.ok) throw Error(r.status); return r; };
  /* Python counts letters, and a script counts some of them, as 𝓝, twice: from one count to the other */
  const units = t => { if (!/[\ud800-\udfff]/.test(t)) return x => x; const M = []; let u = 0; for (const c of t) { M.push(u); u += c.length; } M.push(u); return x => M[x]; };
  const load = async url => { const D = await (await get(url)).json(); D.url = url; for (const p of D.all) { const to = units(p.c); p.s = to(p.s); for (const l of p.x) { const a = to(l[0]); l[1] = to(l[0] + l[1]) - a; l[0] = a; } } return D; };
  /* a whole file, as text. It is asked for once */
  const kept = new Map(), text = (D, f) => { const u = new URL(D.files[f].replace(/\.lean$/, '').replaceAll('/', '.') + '.txt?v=' + D.marks[f], new URL(D.url, document.baseURI)).href; if (!kept.has(u)) kept.set(u, get(u).then(r => r.text()).catch(e => { kept.delete(u); throw e; })); return kept.get(u); };
  /* a long name may break after a point or a low line */
  const named = (e, n) => { e.textContent = ''; e.translate = false; n.split(/(?<=[._])/).forEach((x, i) => { if (i) e.append(make('wbr')); e.append(x); }); return e; };
  /* the comments of a text, from where to where */
  function notes(t) { const L = [], R = /'"'|"(?:\\.|[^"\\])*"|--[^\n]*|\/-|-\//g; let m, deep = 0, from = 0; while ((m = R.exec(t))) { const w = m[0]; if (deep) { if (w === '/-') deep++; else if (w === '-/') { if (!--deep) L.push([from, R.lastIndex]); } else R.lastIndex = m.index + 1; } else if (w === '/-') { deep = 1; from = m.index; } else if (w[0] === '-' && w !== '-/') L.push([m.index, m.index + w.length]); } return L; }
  /* a text of code as one reads it in a file: its lines with their numbers, a dot at every theorem of the proof, and its names, which lead to where they say. at: the pieces in it, each with its place. Every piece is a box of its own, with the comment that belongs to it */
  function sheet(D, t, at, line, colour) {
    const el = make('div', 'file'), parts = new Map(), marks = notes(t).map(([a, b]) => [a, b, 0]), starts = [0]; for (let i = t.indexOf('\n'); i >= 0; i = t.indexOf('\n', i + 1)) starts.push(i + 1); el.translate = false; el.style.setProperty('--digits', String(line + starts.length).length);
    const row = x => { let a = 0, b = starts.length - 1; while (a < b) { const m = (a + b + 1) >> 1; if (starts[m] <= x) a = m; else b = m - 1; } return a; }, words = n => t.slice(starts[n], (starts[n + 1] ?? t.length + 1) - 1), N = marks.slice(), P = [];
    for (const [i, o] of at) { const p = D.all[i], own = p.c.match(/\b(?:theorem|lemma|def|abbrev|structure|inductive|class|instance|opaque|axiom)\s+([^\s:({[]+)/), from = own && own.index + own[0].length - own[1].length; if (own) marks.push([o + from, o + from + own[1].length, 'own', i]); for (const [x, n, to] of p.x) if (!own || x >= from + own[1].length) marks.push([o + x, o + x + n, D.all[to].k === 'theorem' ? '' : 'def', to]);
      const last = P.length ? P.at(-1).b : -1, main = row(o); let a = main; while (a - 1 > last) { const w = words(a - 1), c = N.find(c => c[0] < starts[a] && c[1] > starts[a - 1]); if (c && t.startsWith('/--', c[0]) && row(c[0]) > last) a = row(c[0]); else if (/^\s*@\[|\bin\s*$/.test(w)) a--; else break; } P.push({ i, a, b: row(o + p.c.length - 1), main }); }
    marks.sort((a, b) => a[0] - b[0]); let k = 0, q = 0, box = make('div');
    for (let n = 0; n < starts.length; n++) {
      const p = P[q], w = words(n), l = make('span', 'cl'), end = starts[n] + w.length; let x = starts[n]; if (p && n === p.a) { if (box.firstChild) el.append(box); box = make('div', 'decl'); parts.set(p.i, box); } l.dataset.n = line + n;
      if (p && n === p.main && D.all[p.i].k === 'theorem') { const d = make('i', 'pearl ' + colour(p.i)); d.dataset.to = p.i; l.append(d); }
      while (k < marks.length && marks[k][0] < end) { const [a, b, kind, to] = marks[k]; if (a > x) l.append(t.slice(x, a)); const z = Math.min(b, end), from = Math.max(a, x); let e; if (kind === 0) e = make('span', 'soft', t.slice(from, z)); else { e = make('button', ('nm ' + kind).trim(), t.slice(from, z)); e.type = 'button'; e.dataset.to = to; } l.append(e); x = z; if (b > end) break; k++; }
      l.append(t.slice(x, end) + '\n'); box.append(l); if (p && n === p.b) { el.append(box); box = make('div'); q++; }
    }
    if (box.firstChild) el.append(box); return { el, parts };
  }
  /* the file of a piece, or only the piece while the file has not arrived */
  const alone = (D, i, colour) => sheet(D, D.all[i].c, [[i, 0]], D.all[i].l, colour), whole = (D, f, t, colour) => { const to = units(t); return sheet(D, t, D.all.map((p, i) => [i, p]).filter(([, p]) => p.f === f && p.c).map(([i, p]) => [i, to(p.o)]).sort((a, b) => a[1] - b[1]), 1, colour); };
  const basis = a => a == null ? "Axioms not audited for this piece" : a.length ? "Audited axioms: " + a.join(", ") : "No axioms (audited)";
  const basisShort = a => a == null ? "Axioms: not audited" : `Axioms: ${a.length} audited`;
  root.Proof = { load, text, alone, whole, short, named, make, basis, basisShort };
})(window);
