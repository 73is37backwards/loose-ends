/* The page of a proof: the words beside the mobile, the lists of what holds a piece and of what it holds, and the whole proof in one picture. */
(async () => {
  'use strict';
  const $ = s => document.querySelector(s), { make, named, short } = Proof, { calm } = Shell, box = $('#proof'), stage = $('#mobile'), steps = [...document.querySelectorAll('.climb .step')], all = $('#whole');
  let D; try { D = await Proof.load(box.dataset.tree); } catch { box.classList.add('fixed'); return; } D.at = box.dataset.at;
  /* several theorems can be the result: then it hangs from all of them */
  const A = D.all, top = D.heads.length > 1 ? A.length : D.heads[0]; if (top === A.length) A.push({ n: 'The result', k: 'result', u: D.heads, x: [] });
  const uses = i => A[i].u, users = A.map(() => []); A.forEach((p, i) => p.u.forEach(c => users[c].push(i)));
  const colour = i => i === top ? box.dataset.colour : users[i].length > 1 ? 'sun' : uses(i).length ? 'blue' : 'ink';

  /* ---- where one is. The address says it too, so that the way back of the browser works ---- */
  let way = [], text = null, first = true;
  const tree = new Tree(stage, { uses, top, colour, loose: 'loose' in box.dataset, pick: w => pick(w), point: i => light(i), pull: () => down(1) }), M = tree.m, ways = M.ways();
  const eye = w => uses(M.at(w)).length ? w : w.slice(0, -1), light = i => document.querySelectorAll('.names button').forEach(b => b.classList.toggle('on', +b.dataset.to === i));
  function pick(w, push = true) { way = w; text = null; tell(M.at(w)); tree.sel = w; tree.go(eye(w), tree.shut); if (push) history.pushState({ way: w }, '', w.length ? '#' + A[M.at(w)].n : location.pathname + location.search); see(); wake(); }
  /* a name leads up from here if this piece hangs from it, down if it is where one came from, and else by the shortest way */
  function lead(i) { if (A[i].k !== 'theorem' && A[i].k !== 'result') { text = i; tell(i); history.pushState({ way, text }, '', '#' + A[i].n); return see(); } const here = M.at(way), n = uses(here).indexOf(i), k = way.findIndex((_, n) => M.at(way.slice(0, n)) === i); pick(text === null && n >= 0 ? [...way, n] : k >= 0 ? way.slice(0, k) : i === here ? way : ways.get(i)); }
  const from = () => { const s = history.state; if (s && s.way) return s; const i = A.findIndex(p => p.n === decodeURIComponent(location.hash.slice(1))); return i < 0 ? { way: [] } : ways.has(i) ? { way: ways.get(i) } : { way: [], text: i }; };
  addEventListener('popstate', () => { const s = from(); pick(s.way, false); if (s.text !== undefined) { text = s.text; tell(text); } });

  /* ---- words. A long list shows its first names, and the rest when somebody asks ---- */
  const MANY = 8;
  const list = (title, L) => { const e = make('div', 'names'); e.append(make('h3', '', title)); const u = make('ul'), rest = make('ul'); L.forEach((i, n) => { const l = make('li'), b = make('button', 'go'); b.type = 'button'; b.dataset.to = i; b.append(make('i', colour(i)), named(make('span'), i === top && A[i].k === 'result' ? A[i].n : short(A[i].n))); b.addEventListener('click', () => lead(i)); b.addEventListener('pointerenter', () => { if (Flat.moved()) { tree.lit = i; tree.wake(); } }); b.addEventListener('pointerleave', () => { tree.lit = null; tree.wake(); }); l.append(b); (n < MANY || L.length < MANY + 3 ? u : rest).append(l); }); e.append(u);
    if (rest.firstChild) { const f = make('div', 'fold'), d = make('div'), b = make('button', 'btn line', `Show the other ${rest.children.length}`); b.type = 'button'; b.setAttribute('aria-expanded', false); d.inert = true; d.append(rest); f.append(d); b.addEventListener('click', () => { const on = d.inert; d.inert = !on; f.classList.toggle('open', on); b.setAttribute('aria-expanded', on); b.textContent = on ? 'Show fewer' : `Show the other ${rest.children.length}`; }); e.append(f, b); } return e; };
  function tell(i) {
    const p = A[i], e = $('#piece'); e.textContent = ''; const h = named(make('h2'), p.k === 'result' ? p.n : short(p.n)); if (p.k === 'result') h.translate = true; e.append(h);
    if (i === top) e.append($('#answer').content.cloneNode(true)); if (p.d) { const q = make('p', 'doc'); /* what a comment marks as strong needs no mark here */ p.d.split('`').forEach((x, n) => q.append(n % 2 ? make('code', '', x) : x.replace(/\*\*/g, ''))); e.append(q); }
    if (p.c) { const c = make('div', 'says'); e.append(c); Proof.show(c, D, i, lead); }
    if (p.k === 'theorem' || p.k === 'result') { if (p.u.length) e.append(list(`Hangs from ${p.u.length}`, p.u)); else e.append(make('p', 'soft', 'It hangs from no other theorem here, only from Mathlib.')); if (users[i].length) e.append(list(`Holds ${users[i].length}`, users[i])); }
    else e.append(list('Back to', [M.at(way)]));
  }
  /* a new piece is read from its first line */
  const see = () => { const y = $('#piece').getBoundingClientRect().top, low = matchMedia('(max-width:860px) and (min-height:500px)').matches ? stage.getBoundingClientRect().bottom : 0; if (!tree.shut && y < low) scrollTo({ top: scrollY + y - low - 40, behavior: calm.matches ? 'auto' : 'smooth' }); };
  const down = k => scrollTo({ top: steps[k].getBoundingClientRect().top + scrollY, behavior: calm.matches ? 'auto' : 'smooth' });
  const scene = () => { const shut = steps[1].getBoundingClientRect().top > innerHeight * .5; if (shut !== tree.shut) { tree.go(shut ? [] : eye(way), shut); if (first) { if (tree.trip) tree.land(); } } first = false; }; addEventListener('scroll', scene, { passive: true });
  { const s = from(); way = s.way; tell(s.text ?? M.at(way)); tree.sel = way; if (location.hash && A.some(p => p.n === decodeURIComponent(location.hash.slice(1)))) { tree.shut = false; tree.way = eye(way); tree.cam = null; if (scrollY < 10) scrollTo({ top: steps[1].getBoundingClientRect().top + scrollY, behavior: 'instant' }); } scene(); }

  /* ---- the whole proof: every theorem once, the ones that hold it above, as few crossings as a quick look gives ---- */
  const T = [...ways.keys()], deep = new Map(); { const f = i => { let d = deep.get(i); if (d === undefined) { deep.set(i, 0); d = i === top ? 0 : 1 + Math.max(...users[i].filter(u => ways.has(u)).map(f)); deep.set(i, d); } return d; }; T.forEach(f); }
  const rows = []; for (const i of T) (rows[deep.get(i)] ||= []).push(i); const X = new Map(), mean = (L, x) => L.length ? L.reduce((s, i) => s + X.get(i), 0) / L.length : x; rows.forEach(r => r.forEach((i, n) => X.set(i, n - (r.length - 1) / 2)));
  for (let n = 0; n < 40; n++) for (const r of n % 2 ? [...rows].reverse() : rows) {
    if (r === rows[0]) continue; const want = new Map(r.map(i => [i, mean((n % 2 ? uses(i) : users[i].filter(u => ways.has(u))).concat(n % 2 && !uses(i).length ? users[i].filter(u => ways.has(u)) : []), X.get(i))])); r.sort((a, b) => want.get(a) - want.get(b)); const x = r.map(i => want.get(i));
    for (let k = 0; k < 30; k++) { let go = false; for (let i = 0; i + 1 < x.length; i++) { const g = 1 - x[i + 1] + x[i]; if (g > .01) { x[i] -= g / 2; x[i + 1] += g / 2; go = true; } } if (!go) break; } r.forEach((i, k) => X.set(i, x[k]));
  }
  const xs = [...X.values()], lo = Math.min(...xs), span = Math.max(...xs) - lo || 1; let near = null, spots = [];
  const place = (w, h) => { const m = 16, a = 14, wide = Math.min(w - 2 * m, Math.max(span * 90, 1)), z = (w - wide) / 2, tall = Math.min(h - 40, rows.length * 90); return i => [span === 1 && xs.length < 2 ? w / 2 : z + (X.get(i) - lo) / span * wide, a + tall - (tall - 30) * deep.get(i) / Math.max(1, rows.length - 1)]; };
  const over = i => { const S = new Set([i]); for (const x of S) uses(x).forEach(c => S.add(c)); return S; }; let S = over(M.at(way)), of = M.at(way);
  const picture = new Flat(all, (g, w, h) => {
    const P = Flat.P, at = place(w, h), r = Math.max(2.4, Math.min(9, 90 / Math.sqrt(T.length))), i0 = near ?? M.at(way); if (of !== i0) { S = over(i0); of = i0; } spots = T.map(i => [i, ...at(i)]); const thin = Math.max(.6, Math.min(1.8, 14 / Math.sqrt(T.length)));
    for (const on of [false, true]) { g.strokeStyle = P.ink; g.globalAlpha = T.length > 200 ? on ? .55 : .16 : on ? 1 : .28; g.lineWidth = on ? thin * 1.3 : thin; g.beginPath(); for (const [i, x, y] of spots) { if (S.has(i) !== on) continue; for (const c of uses(i)) { const q = at(c); g.moveTo(x, y); g.lineTo(q[0], q[1]); } if (!uses(i).length) { g.moveTo(x, y); g.lineTo(x, 14); } } g.stroke(); } g.globalAlpha = 1;
    const x0 = Math.min(...spots.map(s => s[1])), x1 = Math.max(...spots.map(s => s[1])); g.fillStyle = P.ink; g.fillRect(x0 - 12, 11, x1 - x0 + 24, 5);
    for (const [i, x, y] of spots) Flat.dot(g, [x, y], i === top ? r * 1.8 : r, P[colour(i)]); const [x, y] = at(i0); g.strokeStyle = P.ink; g.lineWidth = 2.5; g.beginPath(); g.arc(x, y, (i0 === top ? r * 1.8 : r) + 5, 0, Flat.TAU); g.stroke(); return false;
  }), wake = () => { picture.wake(); label(); }, label = () => { const i = near ?? M.at(way); named($('#named'), A[i].k === 'result' ? A[i].n : short(A[i].n)); };
  const nearest = e => { const b = all.getBoundingClientRect(), x = e.clientX - b.left, y = e.clientY - b.top; let best = null, d = 26; for (const [i, a, c] of spots) { const q = Math.hypot(a - x, c - y); if (q < d) { d = q; best = i; } } return best; };
  all.addEventListener('pointermove', e => { if (!Flat.moved() || e.pointerType !== 'mouse') return; const i = nearest(e); all.style.cursor = i === null ? '' : 'pointer'; if (i !== near) { near = i; wake(); } }); all.addEventListener('pointerleave', () => { near = null; wake(); });
  all.addEventListener('click', e => { const i = nearest(e); if (i === null) return; near = null; pick(ways.get(i)); down(1); }); label();
  window.climb = { tree, lead, pick, get way() { return way; }, A, ways };
})();
