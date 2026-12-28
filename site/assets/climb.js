/* The page of a proof: the mobile, beside it the file of the piece that one looks at, with the lists of what holds it and of what it holds, and the whole proof in one picture. */
(async () => {
  'use strict';
  const $ = s => document.querySelector(s), { make, named, short } = Proof, { calm } = Shell, box = $('#proof'), stage = $('#mobile'), steps = [...document.querySelectorAll('.climb .step')], all = $('#whole');
  let D; try { D = await Proof.load(box.dataset.tree); } catch { box.classList.add('fixed'); return; } D.at = box.dataset.at;
  /* several theorems can be the result: then it hangs from all of them */
  const A = D.all, top = D.heads.length > 1 ? A.length : D.heads[0]; if (top === A.length) A.push({ n: 'The result', k: 'result', u: D.heads, x: [] });
  const uses = i => A[i].u, users = A.map(() => []); A.forEach((p, i) => p.u.forEach(c => users[c].push(i)));
  const colour = i => i === top ? box.dataset.colour : users[i].length > 1 ? 'sun' : uses(i).length ? 'blue' : 'ink';

  /* ---- where one is. The address says it too, so that the way back of the browser works. text: a definition that one reads without leaving the piece ---- */
  let way = [], text = null, first = true;
  const pane = $('.pane'), about = $('.about'), views = $('#piece .tray'), tabs = [...views.children], hold = $('.hold'), home = $('#home'), under = $('#under'), spot = $('#spot'); Shell.tray(views);
  const tree = new Tree(stage, { uses, top, colour, loose: 'loose' in box.dataset, pick: w => pick(w), point: i => light(i), pull: () => down(1), foot: () => hold.offsetHeight }), M = tree.m, ways = M.ways(), called = i => A[i].k === 'result' ? A[i].n : short(A[i].n);
  const eye = w => uses(M.at(w)).length ? w : w.slice(0, -1);
  /* what is pointed at in the mobile is marked in the code, and what is pointed at in the code is marked in the mobile */
  const light = i => { pane.querySelectorAll('.on').forEach(e => e.classList.remove('on')); if (i !== null) pane.querySelectorAll(`[data-to="${i}"]`).forEach(e => e.classList.add('on')); named(spot, called(i ?? M.at(way))); };
  function pick(w, push = true) { const old = text === null && w.join() === way.join(); way = w; text = null; tree.lit = null; tell(M.at(w)); tree.sel = w; tree.go(eye(w), tree.shut); if (push && !old) history.pushState({ way: w }, '', w.length ? '#' + A[M.at(w)].n : location.pathname + location.search); see(); wake(); }
  /* a name leads up from here if this piece hangs from it, down if it is where one came from, and else by the shortest way */
  function lead(i) { if (A[i].k !== 'theorem' && A[i].k !== 'result') { if (i === text) return; text = i; tell(i); history.pushState({ way, text }, '', '#' + A[i].n); return see(); } const here = M.at(way), n = uses(here).indexOf(i), k = way.findIndex((_, n) => M.at(way.slice(0, n)) === i); pick(text === null && n >= 0 ? [...way, n] : k >= 0 ? way.slice(0, k) : i === here ? way : ways.get(i)); }
  const from = () => { const s = history.state; if (s && s.way) return s; const i = A.findIndex(p => p.n === decodeURIComponent(location.hash.slice(1))); return i < 0 ? { way: [] } : ways.has(i) ? { way: ways.get(i) } : { way: [], text: i }; };
  addEventListener('popstate', () => { const s = from(); pick(s.way, false); if (s.text !== undefined) { text = s.text; tell(text); } });
  home.addEventListener('click', () => pick([])); under.addEventListener('click', () => pick(text === null ? way.slice(0, -1) : way));

  /* ---- what one reads: the name, and under it the file, or the list of what it hangs from, or of what it holds ---- */
  let cur = null, view = 0, sheet = null, y0 = 0;
  const named_by = i => A.flatMap((p, n) => p.x.some(l => l[2] === i) ? [n] : []), ties = i => A[i].k === 'theorem' || A[i].k === 'result' ? [A[i].u, users[i]] : [[], named_by(i)];
  function tell(i) {
    cur = i; const p = A[i], h = named(make('h2'), called(i)), [U, V] = ties(i), code = !!p.c, held = p.k === 'theorem' || p.k === 'result'; if (!code) h.translate = true; about.replaceChildren(h);
    if (i === top) about.append($('#answer').content.cloneNode(true)); if (code) { const q = make('p', 'place'), a = make('a', '', D.files[p.f].replace(/^problems\/(\w+)\/lean\//, (_, s) => box.dataset.tree.includes(`/${s}.json`) ? '' : s + '/') + ', line ' + p.l); a.href = D.at + D.files[p.f] + '#L' + p.l; a.title = 'See it on GitHub'; q.append(a); about.append(q); }
    [[code, 'Its file'], [U.length, U.length ? `Hangs from ${U.length}` : held ? 'Hangs from Mathlib' : 'A definition'], [V.length, (held ? 'Holds ' : 'Named by ') + V.length]].forEach(([on, t], n) => { tabs[n].disabled = !on; tabs[n].textContent = t; });
    const away = !way.length && text === null, had = [home, under].includes(document.activeElement); home.disabled = under.disabled = away; under.textContent = text === null ? 'One down' : 'Back to its piece'; if (had && away) stage.focus({ preventScroll: true }); named(spot, called(M.at(way)));
    const inside = pane.contains(document.activeElement); show(code ? 0 : 1); if (inside) pane.focus({ preventScroll: true });
  }
  function show(n) { if (view === 0 && sheet) y0 = pane.scrollTop; view = n; Shell.press(views, tabs[n]); if (n === 0) return file(cur); const L = ties(cur)[n - 1], u = make('ul', 'names'); for (const i of L) { const l = make('li'), b = make('button', 'go'), s = make('span'); b.type = 'button'; b.dataset.to = i; b.append(make('i', colour(i)), s); s.append(named(make('b'), called(i))); if (A[i].d) s.append(make('small', '', A[i].d.replace(/\*\*|`/g, ''))); l.append(b); u.append(l); } pane.replaceChildren(u); pane.scrollTop = 0; }
  tabs.forEach((b, n) => b.addEventListener('click', () => { if (n !== view) show(n); }));
  /* the whole file, at the piece. Until it arrives there is the piece alone, and then the rest comes around it without moving it. If it never comes, the piece stays */
  function file(i) {
    const f = A[i].f; if (sheet && sheet.f === f && sheet.all) { const back = !sheet.el.isConnected; if (back) { pane.replaceChildren(sheet.el); pane.scrollTop = y0; if (sheet.now === i) return; } return mark(i, !back); }
    sheet = { ...Proof.alone(D, i, colour), f }; pane.replaceChildren(sheet.el); mark(i, false);
    /* untested: the file arrives while one reads a list */
    Proof.text(D, f).then(t => { if (sheet.f !== f || sheet.all) return; const at = e => e.querySelector('.bead,.nm.own') || e, was = sheet.parts.get(sheet.now), y = was.isConnected ? at(was).getBoundingClientRect().top : null, now = sheet.now; sheet = { ...Proof.whole(D, f, t, colour), f, all: true }; if (y === null) { y0 = 0; return; } pane.replaceChildren(sheet.el); mark(now, false); pane.scrollTop += at(sheet.parts.get(now)).getBoundingClientRect().top - y; const e = sheet.parts.get(now); if (e.offsetTop < pane.scrollTop) pane.scrollTop = e.offsetTop; }, () => {});
  }
  /* the piece that one reads lies on a light ground. In its file, an arrow up marks what holds it, and one down what hangs from it */
  function mark(i, soft) {
    const [U, V] = ties(i), e = sheet.parts.get(i), a = e.offsetTop, z = e.offsetTop + e.offsetHeight; sheet.now = i;
    for (const [n, x] of sheet.parts) { x.classList.toggle('now', n === i); const d = x.querySelector('.bead'), k = U.includes(n) ? 'up' : V.includes(n) ? 'down' : ''; if (d) { d.classList.toggle('up', k === 'up'); d.classList.toggle('down', k === 'down'); d.title = k === 'up' ? 'It holds ' + called(i) : k === 'down' ? 'It hangs from ' + called(i) : ''; } }
    if (a >= pane.scrollTop && z <= pane.scrollTop + pane.clientHeight) return; const far = 1.2 * pane.clientHeight, d = a - pane.scrollTop; /* a long way is not travelled whole: one sees from where one comes, and arrives */ if (Math.abs(d) > far) pane.scrollTop = a - Math.sign(d) * far; pane.scrollTo({ top: a, behavior: soft && !calm.matches ? 'smooth' : 'instant' });
  }
  const to = e => { const b = e.target.closest('[data-to]'); return b ? +b.dataset.to : null; };
  pane.addEventListener('click', e => { const i = to(e); if (i !== null && i !== cur) lead(i); });
  pane.addEventListener('pointerover', e => { if (!Flat.moved() || e.pointerType !== 'mouse') return; const i = to(e); if (i !== tree.lit) { tree.lit = i; light(i); tree.wake(); } }); pane.addEventListener('pointerleave', () => { if (tree.lit !== null) { tree.lit = null; light(null); tree.wake(); } });

  /* ---- the screen of the mobile and the file: who chooses a piece finds it whole ---- */
  const go = y => scrollTo({ top: scrollY + y, behavior: calm.matches ? 'auto' : 'smooth' }), see = () => { const r = steps[1].getBoundingClientRect(); if (tree.shut) return; if (r.top > 1) go(r.top); else if (r.bottom < innerHeight - 1) go(r.bottom - innerHeight); }, down = k => go(steps[k].getBoundingClientRect().top);
  const scene = () => { const shut = steps[1].getBoundingClientRect().top > innerHeight * .5; if (shut !== tree.shut) { tree.go(shut ? [] : eye(way), shut); if (first) { if (tree.trip) tree.land(); } } hold.inert = shut; hold.classList.toggle('open', !shut); first = false; }; addEventListener('scroll', scene, { passive: true });
  { const s = from(); way = s.way; text = s.text ?? null; tell(text ?? M.at(way)); tree.sel = way; if (location.hash && A.some(p => p.n === decodeURIComponent(location.hash.slice(1)))) { tree.shut = false; tree.way = eye(way); tree.cam = null; if (scrollY < 10) scrollTo({ top: steps[1].getBoundingClientRect().top + scrollY, behavior: 'instant' }); } scene(); }

  /* ---- the whole proof: every theorem once, the ones that hold it above, as few crossings as a quick look gives ---- */
  const T = [...ways.keys()], deep = new Map(); { const f = i => { let d = deep.get(i); if (d === undefined) { deep.set(i, 0); d = i === top ? 0 : 1 + Math.max(...users[i].filter(u => ways.has(u)).map(f)); deep.set(i, d); } return d; }; T.forEach(f); }
  const rows = []; for (const i of T) (rows[deep.get(i)] ||= []).push(i); const X = new Map(), mean = (L, x) => L.length ? L.reduce((s, i) => s + X.get(i), 0) / L.length : x; rows.forEach(r => r.forEach((i, n) => X.set(i, n - (r.length - 1) / 2)));
  for (let n = 0; n < 40; n++) for (const r of n % 2 ? [...rows].reverse() : rows) {
    if (r === rows[0]) continue; const want = new Map(r.map(i => [i, mean((n % 2 ? uses(i) : users[i].filter(u => ways.has(u))).concat(n % 2 && !uses(i).length ? users[i].filter(u => ways.has(u)) : []), X.get(i))])); r.sort((a, b) => want.get(a) - want.get(b)); const x = r.map(i => want.get(i));
    for (let k = 0; k < 30; k++) { let go = false; for (let i = 0; i + 1 < x.length; i++) { const g = 1 - x[i + 1] + x[i]; if (g > .01) { x[i] -= g / 2; x[i + 1] += g / 2; go = true; } } if (!go) break; } r.forEach((i, k) => X.set(i, x[k]));
  }
  const xs = [...X.values()], lo = Math.min(...xs), span = Math.max(...xs) - lo || 1; let near = null, spots = [];
  const place = (w, h) => { const m = 16, a = 14, wide = Math.min(w - 2 * m, Math.max(span * 90, 1)), z = (w - wide) / 2, tall = Math.min(h - 40, rows.length * 90); return i => [span === 1 && xs.length < 2 ? w / 2 : z + (X.get(i) - lo) / span * wide, a + tall - (tall - 30) * deep.get(i) / Math.max(1, rows.length - 1)]; };
  const over = i => { const S = new Set([i]); for (const x of S) uses(x).forEach(c => S.add(c)); return S; }; let S = null, of = null; const glow = { x: 0, v: 0 };
  /* the threads are quiet. Those from the piece that is pointed at up to Mathlib light up, and the rest steps back */
  const picture = new Flat(all, (g, w, h, t, dt) => {
    const P = Flat.P, at = place(w, h), many = T.length > 200, r = Math.max(2.4, Math.min(9, 90 / Math.sqrt(T.length))), here = M.at(way), size = i => i === top ? r * 1.8 : r; if (near !== null && of !== near) { S = over(near); of = near; glow.x = Math.min(glow.x, .3); } const busy = Flat.glide(glow, near === null ? 0 : 1, dt, 16); spots = T.map(i => [i, ...at(i)]); const thin = Math.max(.6, Math.min(1.4, 14 / Math.sqrt(T.length)));
    const threads = (L, alpha, wide) => { g.globalAlpha = alpha; g.lineWidth = wide; g.beginPath(); for (const [i, x, y] of L) { for (const c of uses(i)) { const q = at(c); g.moveTo(x, y); g.lineTo(q[0], q[1]); } if (!uses(i).length) { g.moveTo(x, y); g.lineTo(x, 14); } } g.stroke(); };
    g.strokeStyle = P.ink; threads(spots, (many ? .11 : .18) * (1 - .4 * glow.x), thin); if (glow.x > .01) threads(spots.filter(s => S.has(s[0])), (many ? .42 : .58) * glow.x, thin * 1.2); g.globalAlpha = 1;
    const x0 = Math.min(...spots.map(s => s[1])), x1 = Math.max(...spots.map(s => s[1])); g.fillStyle = P.ink; g.fillRect(x0 - 12, 11, x1 - x0 + 24, 5);
    for (const [i, x, y] of spots) { g.globalAlpha = S && !S.has(i) ? 1 - .65 * glow.x : 1; Flat.dot(g, [x, y], size(i), P[colour(i)]); } g.globalAlpha = 1; for (const i of new Set([here, near ?? here])) { const [x, y] = at(i); g.strokeStyle = P.ink; g.lineWidth = i === near ? 2.5 : 2; g.beginPath(); g.arc(x, y, size(i) + 5, 0, Flat.TAU); g.stroke(); } return busy;
  }), wake = () => { picture.wake(); label(); }, label = () => { const i = near ?? M.at(way); named($('#named'), called(i)); };
  const nearest = e => { const b = all.getBoundingClientRect(), x = e.clientX - b.left, y = e.clientY - b.top; let best = null, d = 26; for (const [i, a, c] of spots) { const q = Math.hypot(a - x, c - y); if (q < d) { d = q; best = i; } } return best; };
  all.addEventListener('pointermove', e => { if (!Flat.moved() || e.pointerType !== 'mouse') return; const i = nearest(e); all.style.cursor = i === null ? '' : 'pointer'; if (i !== near) { near = i; wake(); } }); all.addEventListener('pointerleave', () => { near = null; wake(); });
  all.addEventListener('click', e => { const i = nearest(e); if (i === null) return; near = null; pick(ways.get(i)); down(1); }); label();
  window.climb = { tree, lead, pick, get way() { return way; }, get whole() { return !!sheet?.all; }, D, A, ways };
})();
