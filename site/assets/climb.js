/* The page of a proof: the whole dependency DAG by default, with a piece-by-piece mobile view beside the Lean code, dependency lists and search. */
(async () => {
  'use strict';
  const $ = s => document.querySelector(s), { make, named, short } = Proof, { calm } = Shell, box = $('#proof'), stage = $('#mobile'), all = $('#whole');
  // The guide also works without the graph: a native disclosure, never a keyboard trap.
  const guide = $('.reader-guide'), trigger = guide.querySelector('summary');
  const fitGuide = () => guide.style.setProperty('--guide-room', Math.max(0, document.documentElement.clientHeight - $('.piece-bar').getBoundingClientRect().bottom - 8) + 'px');
  guide.addEventListener('toggle', fitGuide); const guideObs = new ResizeObserver(fitGuide); guideObs.observe($('.piece-bar')); guideObs.observe($('.piece-head')); addEventListener('resize', fitGuide); fitGuide();
  guide.addEventListener('keydown', e => { if (guide.open && e.key === 'Escape') { e.preventDefault(); guide.open = false; trigger.focus({ preventScroll: true }); } });
  document.addEventListener('pointerdown', e => { if (!guide.contains(e.target)) guide.open = false; });
  guide.addEventListener('focusout', e => { if (e.relatedTarget && !guide.contains(e.relatedTarget)) guide.open = false; });
  let D; try { D = await Proof.load(box.dataset.tree); } catch { box.classList.add('fixed'); return; } D.at = box.dataset.at;
  /* several theorems can be the result: then it hangs from all of them */
  const A = D.all, top = D.heads.length > 1 ? A.length : D.heads[0]; if (top === A.length) A.push({ n: 'The result', k: 'result', u: D.heads, x: [], a: D.heads.every(i => A[i].a != null) ? [...new Set(D.heads.flatMap(i => A[i].a))].sort() : null });
  const basis = () => A[text ?? M.at(way)].a, rootAxioms = () => A[top].a;
  const uses = i => A[i].u, users = A.map(() => []); A.forEach((p, i) => p.u.forEach(c => users[c].push(i)));
  const colour = i => i === top ? box.dataset.colour : users[i].length > 1 ? 'sun' : uses(i).length ? 'blue' : 'ink';

  /* ---- where one is. The address says it too, so that the way back of the browser works. text: a definition that one reads without leaving the piece ---- */
  let way = [], text = null;
  const pane = $('.pane'), about = $('.about'), views = $('#piece .tray'), tabs = [...views.children], looks = $('.hold .tray'), sizes = [...looks.children], home = $('#home'), back = $('#back'), next = $('#next'); Shell.tray(views); Shell.tray(looks);
  const called = i => A[i].k === 'result' ? A[i].n : short(A[i].n);
  const tree = new Tree(stage, { uses, top, colour, name: called, loose: 'loose' in box.dataset, axioms: basis, rootAxioms, pick: w => pick(w), point: i => light(i) }), M = tree.m, ways = M.ways();
  /* the walk of Next: up along the first thread as far as Mathlib, then the next one, and every theorem once */
  const walk = [], turn = new Map(); (function f(i, w) { turn.set(i, walk.length); walk.push(w); uses(i).forEach((c, n) => { if (!turn.has(c)) f(c, [...w, n]); }); })(top, []);
  const eye = w => uses(M.at(w)).length ? w : w.slice(0, -1);
  /* what is pointed at in the graph is marked in the code, and what is pointed at in the code is marked in the graph */
  const light = i => { pane.querySelectorAll('.on').forEach(e => e.classList.remove('on')); if (i !== null) pane.querySelectorAll(`[data-to="${i}"]`).forEach(e => e.classList.add('on')); };
  /* untested: a browser takes only so many new addresses in a short time. The piece is shown all the same */
  const keep = (s, url) => { try { history.pushState({ ...s, n: (history.state?.n || 0) + 1 }, '', url); } catch { /* the address stays behind */ } };
  function pick(w, push = true) { const old = text === null && w.join() === way.join(); way = w; text = null; tree.lit = null; if (push && !old) keep({ way: w }, w.length ? '#' + (A[M.at(w)].h || A[M.at(w)].n) : location.pathname + location.search); tell(M.at(w)); tree.sel = w; tree.go(eye(w)); if (whole) tree.land(); wake(); }
  /* a name leads up from here if this piece hangs from it, down if it is where one came from, and else by the shortest way */
  function lead(i) { if (A[i].k !== 'theorem' && A[i].k !== 'result') { if (i === text) return; text = i; keep({ way, text }, '#' + (A[i].h || A[i].n)); return tell(i); } const here = M.at(way), n = uses(here).indexOf(i), k = way.findIndex((_, n) => M.at(way.slice(0, n)) === i); pick(text === null && n >= 0 ? [...way, n] : k >= 0 ? way.slice(0, k) : i === here ? way : ways.get(i)); }
  const from = () => { const s = history.state; if (s && s.way) return s; let hash; try { hash = decodeURIComponent(location.hash.slice(1)); } catch { return { way: [] }; } const i = A.findIndex(p => (p.h || p.n) === hash); return i < 0 ? { way: [] } : ways.has(i) ? { way: ways.get(i) } : { way: [], text: i }; };
  addEventListener('popstate', () => { const s = from(); pick(s.way, false); if (s.text !== undefined) { text = s.text; tell(text); } });
  /* Back goes to where one was. Who came by a link to the middle has been nowhere: then it is the piece before, in the walk of Next */
  const been = () => history.state?.n > 0, at = () => turn.get(M.at(way));
  home.addEventListener('click', () => pick([])); next.addEventListener('click', () => pick(walk[at() + 1])); back.addEventListener('click', () => been() ? history.back() : pick(text === null ? walk[at() - 1] : way));
  document.addEventListener('keydown', e => { const b = { ArrowRight: next, ArrowLeft: back }[e.key]; if (!b || e.defaultPrevented || (guide.open && guide.contains(e.target)) || e.target.matches('input, textarea, [contenteditable], #mobile, #whole') || e.repeat || e.metaKey || e.altKey || e.ctrlKey || e.shiftKey) return; e.preventDefault(); if (!b.disabled) b.click(); });

  /* ---- what one reads: the name, and under it the file, or the list of what it hangs from, or of what it holds ---- */
  let cur = null, view = 0, seek = null, found = null, sheet = null, last = 0, dy = 1, lists = {};
  /* what one sees lies on a strip. What comes pushes out what goes, at the pace of the mark of the tray, and a hand that is faster takes the strip from where it is. rest: what becomes of what went out */
  function strip(frame, rest) {
    let on = null; const L = new Set(), at = e => { const m = new DOMMatrix(getComputedStyle(e).transform); return [m.e, m.f]; }, quiet = e => e.getAnimations().forEach(a => a.cancel());
    return (el, dx, dy) => {
      if (el === on) return; const old = on; on = el; if (!el.isConnected) frame.append(el); el.hidden = el.inert = false; el.classList.remove('away'); if (old) old.inert = true;
      if (!old || calm.matches) { if (old) L.add(old); L.delete(el); quiet(el); L.forEach(e => { quiet(e); rest(e); }); L.clear(); return; }
      L.add(old); /* what comes for the first time waits behind all that is still on its way */ const p = at(old), end = (k, d) => d ? d * Math.max(...[...L].map(e => at(e)[k] * d)) : p[k], [x, y] = L.has(el) ? at(el) : [end(0, dx) + dx * (frame.clientWidth + 24), end(1, dy) + dy * (frame.clientHeight + 24)], s = getComputedStyle(frame), time = parseFloat(s.getPropertyValue('--move')) * 1000, easing = s.getPropertyValue('--ease').trim(); L.add(el);
      for (const [e, [a, b]] of [...L].map(e => [e, e === el ? [x, y] : at(e)])) { quiet(e); const go = e.animate([{ transform: `translate(${a}px,${b}px)` }, { transform: `translate(${a - x}px,${b - y}px)` }], { duration: time, easing, fill: 'forwards' }); go.onfinish = () => { L.delete(e); if (e !== on) rest(e); go.cancel(); }; }
    };
  }
  const page = () => { const e = make('div', 'folio'); e.tabIndex = 0; return e; }, turn_ = strip(pane, e => { if ((sheet && e === sheet.leaf) || e === seek) e.classList.add('away'); else e.remove(); });
  const named_by = i => A.flatMap((p, n) => p.x.some(l => l[2] === i) ? [n] : []), ties = i => A[i].k === 'theorem' || A[i].k === 'result' ? [A[i].u, users[i]] : [[], named_by(i)];
  function tell(i) {
    cur = i; lists = {}; const p = A[i], h = named(make('h2'), called(i)), [U, V] = ties(i), code = !!p.c, held = p.k === 'theorem' || p.k === 'result'; if (!code) h.translate = true; about.replaceChildren(h);
    const a = $('.place a');
    if (code) {
      const file = D.files[p.f].replace(/^problems\/(\w+)\/lean\//, (_, s) => box.dataset.tree.includes(`/${s}.json`) ? '' : s + '/');
      const name = make('span', 'source-file', file); name.translate = false;
      a.replaceChildren(name, make('span', 'source-line', ', line ' + p.l)); a.href = D.at + D.files[p.f] + '#L' + p.l; a.title = file + ', line ' + p.l;
    } else { a.textContent = 'On GitHub'; a.href = box.dataset.code; a.removeAttribute('title'); }
    const union = p.k === 'result', audit = $('#audit-subject'), setEl = $('#audit-set'); audit.translate = union;
    audit.textContent = union ? p.a == null ? 'Headline audit incomplete' : 'Union of audited headlines' : p.n;
    if (union && p.a == null) setEl.textContent = 'Some headlines have no report; the union is unknown.';
    else if (p.a && p.a.length) {
      setEl.replaceChildren(make('span', 'ax-sr', 'Audited axioms: '), ...p.a.flatMap((ax, k) => k ? [make('span', 'ax-sr', ', '), make('span', 'ax-chip', ax)] : [make('span', 'ax-chip', ax)]));
    } else setEl.textContent = Proof.basis(p.a);
    $('#axiom-evidence').title = Proof.basis(p.a); tree.wake(); wake();
    [[code, 'Its file'], [U.length, U.length ? `Hangs from ${U.length}` : held ? 'Hangs from Mathlib' : 'A definition'], [V.length, (held ? 'Holds ' : 'Named by ') + V.length]].forEach(([on, t], n) => { tabs[n].disabled = !on; tabs[n].textContent = t; });
    const had = document.activeElement; home.disabled = !way.length && text === null; back.disabled = home.disabled && !been(); next.disabled = at() === walk.length - 1; if (had && had.disabled) (had === next ? back : next).focus({ preventScroll: true }); /* the next file is asked for before somebody goes there */ const then = !next.disabled && A[M.at(walk[at() + 1])]; if (then) Proof.text(D, then.f).catch(() => {});
    const inside = pane.contains(document.activeElement), n = turn.get(i) ?? Infinity; dy = n < last ? -1 : 1; last = n; show(code ? 0 : 1); fitGuide(); if (inside) pane.querySelector('.folio:not([inert])').focus({ preventScroll: true });
  }
  /* a row of a list: the name, and what the piece says: its comment, or else what Lean has after its name */
  const said = p => { const m = p.c.match(/\b(?:theorem|lemma|def|abbrev|structure|inductive)\s+[^\s:({[]+/); return m ? p.c.slice(m.index + m[0].length, p.s).replace(/\s+/g, ' ').replace(/^ ?:(?!=) ?| ?(:=|where)? ?$/g, '').trim() : ''; }, words = d => d.replace(/\*\*|`/g, '');
  const row = (i, full) => { const p = A[i], l = make('li'), b = make('button', 'go'), s = make('span'), t = full && p.c && !p.d ? said(p) : ''; b.type = 'button'; b.dataset.to = i; b.append(make('i', (p.k === 'theorem' ? '' : 'def ') + colour(i)), s); s.append(named(make('b'), called(i))); if (p.d) s.append(make('small', '', words(p.d))); else if (t) { const e = make('small', 'lean', t); e.translate = false; s.append(e); } l.append(b); return l; };
  /* every piece of the proof, file by file, and a field that looks for them by name or by a word of their comments. What it finds stays lit in the picture of the whole proof */
  function finder() {
    seek = page(); seek.classList.add('seek'); const bar = make('div', 'find'), list = make('div', 'seek-list'), none = make('p', 'none'), G = [], F = D.files.map((f, n) => [f, A.flatMap((p, i) => p.f === n && p.c && (p.k !== 'theorem' || ways.has(i)) ? [i] : []).sort((a, b) => A[a].l - A[b].l)]);
    bar.innerHTML = '<svg viewBox="0 0 24 24" aria-hidden="true"><circle cx="10" cy="10" r="7"/><path d="M15.4 15.4 22 22"/></svg><input type="search" aria-label="Find a piece of the proof" placeholder="Name or word" autocomplete="off" autocapitalize="off" spellcheck="false"><output></output><button type="button" aria-label="Clear the search"><svg viewBox="0 0 24 24" aria-hidden="true"><path d="M5 5 19 19M19 5 5 19"/></svg></button>'; none.hidden = true; list.append(none); seek.append(bar, list); seek.list = list;
    for (const [f, L] of F) if (L.length) { const g = make('section'), u = make('ul', 'names'), R = L.map(i => { const e = row(i); u.append(e); return { i, e, t: (A[i].n + ' ' + words(A[i].d || '')).toLowerCase() }; }); g.style.setProperty('--tall', 48 + L.reduce((s, i) => s + (A[i].d ? 66 : 44), 0) + 'px'); g.append(named(make('h3'), f.replace(/^problems\/\w+\/lean\//, '')), u); list.append(g); G.push([g, R]); }
    const q = bar.querySelector('input'), out = bar.querySelector('output'), first = () => { const t = q.value.trim().toLowerCase(), L = [...list.querySelectorAll('li:not([hidden]) .go')].filter(b => !b.closest('section').hidden); return L.find(b => called(+b.dataset.to).toLowerCase() === t) || L[0]; };
    const look = () => { const W = q.value.toLowerCase().split(/\s+/).filter(Boolean), S = new Set; for (const [g, R] of G) { let any = false; for (const r of R) { const ok = W.every(w => r.t.includes(w)); r.e.hidden = !ok; if (ok) { any = true; S.add(r.i); } } g.hidden = !any; } bar.classList.toggle('some', !!W.length); out.textContent = W.length ? S.size + ' found' : ''; none.hidden = !!S.size; none.textContent = `Nothing found for “${q.value.trim()}”.`; seek.found = W.length ? S : null; list.scrollTop = 0; shine(); };
    q.addEventListener('input', look); bar.querySelector('button').addEventListener('click', () => { q.value = ''; look(); q.focus({ preventScroll: true }); });
    q.addEventListener('keydown', e => { if (e.key === 'Enter') { const b = first(); if (b) b.click(); } else if (e.key === 'Escape') { e.preventDefault(); if (q.value) { q.value = ''; look(); } else { const n = tabs[0].disabled ? 1 : 0; show(n); tabs[3].focus({ preventScroll: true }); } } });
    return seek;
  }
  const shine = () => { found = view === 3 ? seek.found : null; wake(); };
  function search(dx) {
    const e = seek || finder(), list = e.list; e.querySelectorAll('[aria-current]').forEach(b => b.removeAttribute('aria-current')); turn_(e, dx, 0); const b = e.querySelector(`[data-to="${cur}"]`); if (b) b.setAttribute('aria-current', 'true');
    /* it opens at the piece that one reads. A finger asks for the keys itself */ if (b && !e.found) list.scrollTop += b.getBoundingClientRect().top - list.getBoundingClientRect().top - list.clientHeight * .4; if (matchMedia('(hover:hover)').matches) e.querySelector('input').focus({ preventScroll: true });
  }
  document.addEventListener('keydown', e => {
    if (e.defaultPrevented || e.metaKey || e.ctrlKey || e.altKey || e.target.matches('input, textarea, [contenteditable]')) return;
    if (e.key === '/') { e.preventDefault(); guide.open = false; if (view !== 3) show(3); seek.querySelector('input').focus({ preventScroll: true }); }
    else if (e.key === '?') { e.preventDefault(); guide.open = !guide.open; (guide.open ? guide.querySelector('.guide-body') : trigger).focus({ preventScroll: true }); }
  });
  /* the arrows go along the names of a list, and from the first one up to the field */
  pane.addEventListener('keydown', e => { const d = { ArrowDown: 1, ArrowUp: -1 }[e.key]; if (!d || e.metaKey || e.altKey || e.ctrlKey) return; const L = [...pane.querySelectorAll('.folio:not([inert]) .go')].filter(b => b.checkVisibility()), n = L.indexOf(e.target), on = e.target.matches('input') ? d > 0 && L[0] : n < 0 ? null : L[n + d] || (d < 0 && view === 3 && seek.querySelector('input')); if (on) { e.preventDefault(); on.focus(); } });
  function show(n) { const dx = Math.sign(n - view); view = n; Shell.press(views, tabs[n]); if (seek) shine(); if (n === 0) return file(cur, dx); if (n === 3) return search(dx); if (lists[n]) return turn_(lists[n], dx, 0); const L = ties(cur)[n - 1], u = make('ul', L.length < 5 ? 'names few' : 'names'); for (const i of L) u.append(row(i, true)); const e = lists[n] = page(); e.append(u); turn_(e, dx, dx ? 0 : dy); }
  tabs.forEach((b, n) => b.addEventListener('click', () => { if (n !== view) show(n); }));
  /* the whole file, at the piece. Until it arrives there is the piece alone, and then the rest comes around it without moving it. If it never comes, the piece stays */
  function file(i, dx) {
    const f = A[i].f, old = sheet && sheet.leaf; if (sheet && sheet.f === f && sheet.all) { const back = old.inert; turn_(old, dx, 0); if (!back || sheet.now !== i) mark(i, !back); return; }
    sheet = { ...Proof.alone(D, i, colour), f, leaf: page() }; sheet.leaf.append(sheet.el); if (old && old.classList.contains('away')) old.remove(); turn_(sheet.leaf, dx, dx ? 0 : dy); mark(i, false);
    Proof.text(D, f).then(t => { if (sheet.f !== f || sheet.all) return; const at = e => e.querySelector('.pearl,.nm.own') || e, { leaf, now } = sheet, y = at(sheet.parts.get(now)).getBoundingClientRect().top; sheet = { ...Proof.whole(D, f, t, colour), f, leaf, all: true }; leaf.replaceChildren(sheet.el); mark(now, false); const e = sheet.parts.get(now); leaf.scrollTop += at(e).getBoundingClientRect().top - y; if (e.offsetTop < leaf.scrollTop) leaf.scrollTop = e.offsetTop; }, () => {});
  }
  /* the piece that one reads lies on a light ground. In its file, an arrow up marks what holds it, and one down what hangs from it */
  function mark(i, soft) {
    const [U, V] = ties(i), e = sheet.parts.get(i), a = e.offsetTop, z = e.offsetTop + e.offsetHeight; sheet.now = i;
    for (const [n, x] of sheet.parts) { x.classList.toggle('now', n === i); const d = x.querySelector('.pearl'), k = U.includes(n) ? 'up' : V.includes(n) ? 'down' : ''; if (d) { d.classList.toggle('up', k === 'up'); d.classList.toggle('down', k === 'down'); d.title = k === 'up' ? 'It holds ' + called(i) : k === 'down' ? 'It hangs from ' + called(i) : ''; } }
    const q = sheet.leaf; if (a >= q.scrollTop && z <= q.scrollTop + q.clientHeight) return; const far = 1.2 * q.clientHeight, d = a - q.scrollTop; /* a long way is not travelled whole: one sees from where one comes, and arrives */ if (Math.abs(d) > far) q.scrollTop = a - Math.sign(d) * far; q.scrollTo({ top: a, behavior: soft && !calm.matches ? 'smooth' : 'instant' });
  }
  const to = e => { const b = e.target.closest('[data-to]'); return b ? +b.dataset.to : null; };
  pane.addEventListener('click', e => { const i = to(e); if (i !== null && i !== cur) lead(i); else if (i !== null && view === 3) show(0); });
  const over_ = i => { if (i === tree.lit) return; tree.lit = i; near = i !== null && ways.has(i) ? i : null; light(i); tree.wake(); wake(); };
  pane.addEventListener('pointerover', e => { if (Flat.moved() && e.pointerType === 'mouse') over_(to(e)); }); pane.addEventListener('pointerleave', () => over_(null));

  /* ---- the whole proof DAG (default) and the piece-by-piece mobile ---- */
  let whole = true, near = null, beam = null, pins_ = [], tip_ = null, spots = [], picture = null; const wake = () => { if (picture) picture.wake(); };
  const swap = strip(stage.parentNode, e => { e.hidden = true; });
  sizes.forEach((b, n) => b.addEventListener('click', () => {
    const want = n === 0;
    if (whole === want) return;
    whole = want; Shell.press(looks, b);
    if (whole && !picture) picture = draw();
    if (!whole && stage.hidden && tree.trip) tree.land();
    swap(whole ? all : stage, whole ? -1 : 1, 0);
    tree.lit = near = null; tip_ = null; light(null); tree.wake(); wake();
  }));

  /* Every theorem once, in rows from the result up to Mathlib. layers.js says where each one stands and which way every thread goes */
  function draw() {
    const T = [...ways.keys()], { row, rows, x: X, lanes } = Layers.layers(T, top, uses), par = new Map(T.map(i => [i, users[i].filter(u => ways.has(u))])), chd = new Map(T.map(i => [i, uses(i)]));
    const xs = [...X.values(), ...[...lanes.values()].flat()], lo = Math.min(...xs), span = Math.max(...xs) - lo;
    /* a row is as high as the crowd between it and the next one asks for, within limits */
    const place = (w, h) => {
      const m = Math.max(32, Math.min(56, w * .07)), bar = Math.max(44, Math.min(104, h * .3 + 8)), room = Math.max(36, h - bar - Math.max(36, Math.min(54, h * .08))), wide = Math.min(w - 2 * m, Math.max(span, 1) * 84), z = (w - wide) / 2, tall = Math.min(room, rows * 116), a = bar + (room - tall) * .35, first = Math.max(24, Math.min(42, tall / (rows + .4))), step = rows > 1 ? (tall - first) / (rows - 1) : 0, foot = rows > 2 ? Math.max(0, 26 - step) : 0; /* the result is the largest piece, and has its ring: the next row stays clear of it */
      return { bar: a, x: v => span ? z + (v - lo) / span * wide : w / 2, y: r => r >= rows ? a : a + tall - (r && rows > 2 ? step + foot + (r - 1) * (step - foot / (rows - 2)) : step * r) };
    };
    const over = i => { const S = new Set([i]); for (const x of S) for (const c of chd.get(x)) S.add(c); return S; };
    const under = i => { const S = new Set([i]); for (const x of S) for (const u of par.get(x)) S.add(u); return S; };
    let S = null, P_ = null, of = null, was = '', kept = null, selId = -1, selCone = null, selDirect = null;
    const glow = { x: 0, v: 0 }, pale = { x: 0, v: 0 }, ring = { x: { x: 0, v: 0 }, y: { x: 0, v: 0 } };
    /* the threads as they lie at this size: each one a path of its own, so that any choice of them is one drawing */
    let laid = null; const radius = w => Math.max(2.2, Math.min(9.5, 76 / Math.sqrt(T.length), .44 * (w - 72) / (span || 1)));
    const lay = (w, h) => {
      const at = place(w, h), spots = T.map(i => [i, at.x(X.get(i)), at.y(row.get(i))]), clear = 2.3 * radius(w) + 1; /* in a large proof the pieces of a row would touch: there they take more room, and the threads pass behind them */
      for (let r = 0; r < rows; r++) { const L = spots.filter(s => row.get(s[0]) === r).sort((a, b) => a[1] - b[1]); if (L.some((s, k) => k && s[1] - L[k - 1][1] < clear)) Layers.spread(L.map(s => s[1]), clear, at.x(lo), at.x(lo + span)).forEach((x, k) => { L[k][1] = x; }); }
      const pos = new Map(spots.map(([i, x, y]) => [i, [x, y]])), ropes = [];
      for (const [i, x, y] of spots) for (const c of chd.get(i).length ? chd.get(i) : [null]) {
        const L = lanes.get(i + ',' + (c ?? '')), P = [[x, y], ...L.map((v, k) => [at.x(v), at.y(row.get(i) + 1 + k)])], path = new Path2D(); if (c !== null) P.push(pos.get(c));
        Layers.through(P, (x, y, a, b, c, d, X, Y) => { path.moveTo(x, y); if (Math.abs(x - X) < .01) path.lineTo(X, Y); else path.bezierCurveTo(a, b, c, d, X, Y); }, c === null); ropes.push({ i, c, P, path });
      }
      return { key: w + ' ' + h, bar: at.bar, ends: [at.x(lo), at.x(lo + span)], spots, pos, ropes, sets: new Map() };
    };
    /* the threads of one kind, joined once and kept while the kind is the same */
    const some = (name, of, f) => { const S = laid.sets, old = S.get(name); if (old && old.of === of) return old.path; const path = new Path2D(); for (const l of laid.ropes) if (f(l.i, l.c)) path.addPath(l.path); S.set(name, { of, path }); return path; };

    const flat = new Flat(all, (g, w, h, t, dt) => {
      if (!laid || laid.key !== w + ' ' + h) laid = lay(w, h); const P = Flat.P, soil = getComputedStyle(all.parentElement).backgroundColor;
      const many = T.length > 180;
      const r = radius(w);
      const here = M.at(way), atRoot = here === top;
      const size = i => i === top ? Math.max(8, r * 1.65) : users[i].length > 1 ? r * 1.15 : r;
      if (here !== selId) {
        selId = here;
        selCone = atRoot ? null : new Set([...over(here), ...under(here)]);
        selDirect = new Set([here, ...chd.get(here), ...par.get(here)]);
      }
      if (near !== null && of !== near) { S = over(near); P_ = new Set(par.get(near)); of = near; glow.x = Math.min(glow.x, .3); }
      if (found) kept = found;
      const top_ = laid.bar, posMap = laid.pos, fade = Flat.glide(pale, found ? 1 : 0, dt, 16), busy = Flat.glide(glow, near === null ? 0 : 1, dt, 16) || fade; spots = laid.spots;
      const thin = Math.max(.7, Math.min(1.5, 13 / Math.sqrt(T.length)));

      /* 1. The threads */
      const threads = (name, of, f, alpha, width) => { if (alpha <= .005) return; g.globalAlpha = alpha; g.lineWidth = width; g.stroke(some(name, of, f)); };
      g.strokeStyle = P.ink;
      const dim = 1 - .45 * glow.x;
      if (atRoot) {
        threads('all', top, () => true, (many ? .08 : .20) * dim, thin);
        threads('first', top, (i, c) => i === top && c !== null, .46 * dim, thin * 1.2);
      } else {
        threads('rest', here, (i, c) => !(selCone.has(i) && (c === null || selCone.has(c))), (many ? .06 : .09) * dim, thin * .85);
        threads('cone', here, (i, c) => selCone.has(i) && (c === null || selCone.has(c)), (many ? .24 : .32) * dim, thin);
        threads('next', here, (i, c) => (i === here || c === here) && c !== null, .56 * dim, thin * 1.3);
      }
      if (glow.x > .01 && S) {
        threads('lit', of, (i, c) => S.has(i) && (c === null || S.has(c)), (many ? .46 : .68) * glow.x, thin * 1.35);
        if (P_ && P_.size) threads('held', of, (i, c) => c === of && P_.has(i), .42 * glow.x, thin * 1.2);
      }
      g.globalAlpha = 1;

      /* 2. Architectural Mathlib beam and individual audited axiom stems (hover each stem for its own tooltip) */
      const [x0, x1] = laid.ends;
      const bx0 = Math.max(20, Math.min(x0 - 20, w / 2 - 64)), bx1 = Math.min(w - 20, Math.max(x1 + 20, w / 2 + 64));
      beam = [bx0, bx1, top_]; pins_ = [];
      g.fillStyle = P.ink; g.fillRect(bx0, top_ - 1.5, bx1 - bx0, 3);
      const ax = rootAxioms() || [], activeAx = tip_ && tip_.ax >= 0 ? tip_.ax : -1;
      if (top_ > 34 && ax.length) {
        const stem = Math.min(18, top_ - 18);
        for (let i = 0; i < ax.length; i++) {
          const x = bx0 + (bx1 - bx0) * (ax.length === 1 ? .5 : .2 + .6 * i / (ax.length - 1));
          const on = i === activeAx, pr = on ? 4.8 : 3.6;
          pins_.push({ i, name: ax[i], x, bar: top_, nail: top_ - stem, r: pr });
          g.globalAlpha = activeAx >= 0 && !on ? .35 : 1;
          Flat.line(g, [x, top_], [x, top_ - stem], on ? 2.4 : 1.8, P.ink);
          Flat.dot(g, [x, top_ - stem], pr, P.ink);
          if (on) { g.strokeStyle = P.ink; g.lineWidth = 1.6; g.beginPath(); g.arc(x, top_ - stem, pr + 4.5, 0, Flat.TAU); g.stroke(); }
        }
        g.globalAlpha = 1;
      }

      /* 3. Nodes with crisp flat knockout halos */
      const halo = r >= 3;
      const paintNodes = (L, extra) => {
        for (const [i, x, y] of L) {
          const rad = Math.max(size(i), extra);
          const inSel = atRoot || selCone.has(i) || i === here;
          const inHover = !S || S.has(i) || (P_ && P_.has(i));
          const baseA = inSel ? 1 : .36;
          const hoverA = inHover ? 1 : 1 - .62 * glow.x;
          const searchA = extra || !kept || i === near || i === here ? 1 : 1 - .78 * pale.x;
          const alpha = baseA * hoverA * searchA;
          if (halo && alpha > .5) { g.globalAlpha = 1; Flat.dot(g, [x, y], rad + 2.4, soil); }
          g.globalAlpha = alpha;
          Flat.dot(g, [x, y], rad, P[colour(i)]);
        }
      };
      paintNodes(kept ? spots.filter(s => !kept.has(s[0])) : spots, 0);
      if (kept) paintNodes(spots.filter(s => kept.has(s[0])), Math.max(4, r * 1.1) * pale.x);
      g.globalAlpha = 1;

      /* 4. Gliding selection ring and hover ring */
      const circle = (x, y, rad, lw) => { g.strokeStyle = P.ink; g.lineWidth = lw; g.beginPath(); g.arc(x, y, rad + 5.5, 0, Flat.TAU); g.stroke(); };
      const [hx, hy] = posMap.get(here);
      if (was !== w + ' ' + h) { ring.x.x = hx; ring.y.x = hy; ring.x.v = ring.y.v = 0; }
      was = w + ' ' + h;
      const a = Flat.glide(ring.x, hx, dt, 12, .1), b = Flat.glide(ring.y, hy, dt, 12, .1);
      circle(ring.x.x, ring.y.x, size(here), 2.2);
      if (near !== null && near !== here) { const [nx, ny] = posMap.get(near); circle(nx, ny, size(near), 1.8); }

      /* 5. Refined in-canvas tooltip for hovered theorem node, individual axiom stem, or Mathlib beam */
      if (near !== null) {
        const [nx, ny] = posMap.get(near);
        Tree.tag(g, called(near), nx, ny, w, h, size(near) + 10);
      } else if (tip_) {
        Tree.tag(g, tip_.title, tip_.x, tip_.y, w, h, tip_.off, tip_.sub);
      }
      return busy || a || b;
    });

    const nearest = e => { const b = all.getBoundingClientRect(), x = e.clientX - b.left, y = e.clientY - b.top; let best = null, d = 24; for (const [i, a, c] of spots) { const q = Math.hypot(a - x, c - y); if (q < d) { d = q; best = i; } } return best; };
    const findTip = (x, y) => {
      let best = null, d = 28;
      for (const p of pins_) {
        if (y >= p.nail - 22 && y <= p.bar - 2) {
          const dx = Math.abs(x - p.x);
          if (dx < d) { d = dx; best = { ax: p.i, title: p.name, sub: Tree.axDesc(p.name), x: p.x, y: p.nail, off: p.r + 6 }; }
        }
      }
      if (best) return best;
      if (beam && x >= beam[0] - 8 && x <= beam[1] + 8 && Math.abs(y - beam[2]) <= 12) return { ax: -1, title: 'Mathlib', sub: 'External library foundation', x, y: beam[2], off: 10 };
      return null;
    };
    all.addEventListener('pointermove', e => {
      if (!Flat.moved() || e.pointerType !== 'mouse') return;
      const b = all.getBoundingClientRect(), x = e.clientX - b.left, y = e.clientY - b.top;
      const i = nearest(e);
      all.style.cursor = i === null ? '' : 'pointer';
      over_(i);
      const nt = i === null ? findTip(x, y) : null;
      const ch = (nt?.title !== tip_?.title) || (nt?.ax !== tip_?.ax) || (nt && nt.ax < 0);
      tip_ = nt;
      if (ch) wake();
    });
    all.addEventListener('pointerleave', () => { over_(null); if (tip_) { tip_ = null; wake(); } });
    all.addEventListener('keydown', e => Tree.keyWay(e, M, way, pick));
    all.addEventListener('click', e => { const i = nearest(e); if (i !== null) lead(i); });
    flat.ropes = () => laid ? laid.ropes : []; return flat;
  }

  /* ---- it opens where the address says, with the whole proof DAG active by default ---- */
  { const s = from(); way = s.way; text = s.text ?? null; tree.sel = way; tree.way = eye(way); tree.cam = null; picture = draw(); swap(all); tell(text ?? M.at(way)); tree.wake(); wake(); }
  /* what the label over the picture says */ const told = () => whole ? near !== null ? called(near) : tip_ ? tip_.title : '' : tree.lit !== null ? called(tree.lit) : tree.word;
  window.climb = { tree, get told() { return told(); }, lead, pick, walk, spots: () => spots, get beam() { return beam; }, ropes: () => picture?.ropes() ?? [], get way() { return way; }, get filed() { return !!sheet?.all; }, D, A, ways };
})();
