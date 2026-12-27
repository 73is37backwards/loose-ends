(function () {
  'use strict';
  const $ = s => document.querySelector(s), C = Circle, M = C.M, { calm, tray, press, onTheme, isDark, words } = Shell, { P, TAU, on, dot, line, poly, follow, ease } = Flat, col2 = i => i ? P.sun : P.blue, mod = (x, m) => (x % m + m) % m, wide = () => innerWidth > 860;

  /* ---- 1. paint ---- */
  const N = 210, paint = new Uint8Array(N); let brush = 0, turn = .03, cur = 0, keys = false, shown = -1, fade = 1;
  const col = x => paint[mod(Math.floor(x), N)], tile = p => paint[Math.floor(mod(p, M) / M * N)];
  const arcsPaint = k => { const cuts = Array.from({ length: k }, () => Math.floor(Math.random() * N)); for (let i = 0; i < N; i++) paint[i] = cuts.filter(c => c <= i).length % 2; };
  const say = () => { let ok = 0; for (let x = 0; x < N / 7; x++) if (C.trap(i => col(x + i * N / 7)) >= 0) ok++; words($('#live'), 'Trapped at {0} of 30 positions of the seven points.', ok); };
  const hero = new Ring($('#ring'), (g, w, h, R, dt) => {
    if (!calm.matches) turn = (turn + dt * .022) % 1; const x = turn * N, k = C.trap(i => col(x + i * N / 7)); if (k !== shown) { shown = k; fade = calm.matches ? 1 : 0; } fade = Math.min(1, fade + dt * 5);
    Ring.seven(g, w, h, R, turn, i => col(x + i * N / 7), k, Flat.out(fade)); if (keys) { const p = on(w, h, (cur + .5) / N, R * .89); dot(g, p, R * .045, P.paper); dot(g, p, R * .032, P.red); } return fade < 1;
  }, { spin: true, pad: 12 });
  let held = null;
  const where = e => { const r = hero.el.getBoundingClientRect(); return mod(Math.floor(Math.atan2(e.clientX - r.left - r.width / 2, r.top + r.height / 2 - e.clientY) / TAU * N), N); };
  function stroke(a, b) { let d = mod(b - a, N); if (d > N / 2) d -= N; const s = Math.sign(d) || 1; for (let i = 0; i <= Math.abs(d); i++) for (let q = -3; q <= 3; q++) paint[mod(a + s * i + q, N)] = brush; say(); hero.set(paint, b); }
  hero.el.addEventListener('pointerdown', e => { if (e.button) return; keys = false; held = where(e); hero.el.setPointerCapture(e.pointerId); stroke(held, held); });
  hero.el.addEventListener('pointermove', e => { if (held === null) return; const x = where(e); if (x !== held) { stroke(held, x); held = x; } });
  for (const t of ['pointerup', 'pointercancel', 'lostpointercapture']) hero.el.addEventListener(t, () => held = null);
  hero.el.addEventListener('keydown', e => { const d = { ArrowRight: 3, ArrowLeft: -3, ArrowUp: -3, ArrowDown: 3 }[e.key]; if (d) { keys = true; cur = mod(cur + d, N); hero.wake(); } else if (e.key === ' ') { keys = true; stroke(cur, cur); } else return; e.preventDefault(); });
  hero.el.addEventListener('blur', () => { keys = false; hero.wake(); });
  tray($('#brush')); [...$('#brush').querySelectorAll('button')].forEach((b, i) => b.onclick = () => { brush = i; press($('#brush'), b); });
  const redo = f => () => { f(); say(); hero.set(paint, Math.floor(Math.random() * N)); };
  /* arcs, then a new stripe pattern, then every tile at random */
  let st = 0, turnOf = 0; $('#mix').onclick = redo(() => { const k = turnOf++ % 3; if (!k) arcsPaint(6 + 2 * Math.floor(Math.random() * 9)); else if (k === 1) { st = st % 12 + 1; for (let i = 0; i < N; i++) paint[i] = C.stripe(st, i, N); } else for (let i = 0; i < N; i++) paint[i] = Math.random() < .5 ? 0 : 1; });
  { const cuts = [0, 24, 43, 73, 91, 118, 130, 165, 186]; for (let i = 0; i < N; i++) paint[i] = cuts.filter(c => c <= i).length % 2; }
  hero.set(paint);

  /* ---- 2. seven points ---- */
  let mask = 0b0010110; const bit = (m, i) => m >> i & 1, mono = m => C.LINES.map(l => bit(m, l[0]) === bit(m, l[1]) && bit(m, l[1]) === bit(m, l[2])), pop = [0, 0, 0, 0, 0, 0, 0], vel = pop.slice(), rise = pop.slice(); let over = -1;
  const seven = new Flat($('#hept'), (g, w, h, t, dt) => {
    const R = w / 2 * .8, p = [0, 1, 2, 3, 4, 5, 6].map(i => on(w, h, i / 7, R)), ok = mono(mask); let busy = false;
    g.globalAlpha = .4; g.strokeStyle = P.ink; g.lineWidth = w / 380; g.beginPath(); for (let i = 0; i < 7; i++) for (let j = i + 1; j < 7; j++) { g.moveTo(p[i][0], p[i][1]); g.lineTo(p[j][0], p[j][1]); } g.stroke();
    for (let i = 0; i < 7; i++) { const k = ok[i] ? 1 : 0; rise[i] = calm.matches || !seven.seen ? k : rise[i] + (k - rise[i]) * Math.min(1, dt * 10); if (Math.abs(k - rise[i]) > .01) busy = true; else rise[i] = k; if (rise[i] > .01) { poly(g, C.LINES[i].map(v => p[v])); g.fillStyle = g.strokeStyle = col2(bit(mask, C.LINES[i][0])); g.globalAlpha = .5 * rise[i]; g.fill(); g.globalAlpha = rise[i]; g.lineWidth = w / 160; g.lineJoin = 'round'; g.stroke(); } }
    g.globalAlpha = 1; for (let i = 0; i < 7; i++) { const to = over === i ? .16 : 0; vel[i] += ((to - pop[i]) * 420 - vel[i] * 24) * dt; pop[i] += vel[i] * dt; if (calm.matches || Math.abs(to - pop[i]) + Math.abs(vel[i]) * .1 < .004) { pop[i] = to; vel[i] = 0; } else busy = true; const r = w * .052 * (1 + pop[i]); dot(g, p[i], r + w / 90, P.paper); dot(g, p[i], r, col2(bit(mask, i))); } seven.seen = true; return busy;
  }, () => seven && seven.onsize && seven.onsize());
  const kick = i => { if (!calm.matches) vel[i] = 5; };
  const pins = new Pins({ el: seven.el, xy: (a, r = 1) => seven.w ? on(seven.w, seven.h, a, seven.w * .4 * r) : null, set onsize(f) { seven.onsize = f; } }, $('#hpins'), i => { mask ^= 1 << i; kick(i); hept(); }, 104); pins.set(7); pins.b.forEach((b, i) => { b.onpointerenter = () => { over = i; seven.wake(); }; b.onpointerleave = () => { over = -1; seven.wake(); }; });
  const wall = $('#wall'), small = [];
  for (let m = 0; m < 128; m++) {
    const b = document.createElement('button'), c = document.createElement('canvas'); c.width = c.height = 88; b.type = 'button'; b.setAttribute('aria-label', 'Colouring ' + (m + 1)); b.setAttribute('aria-pressed', 'false'); b.append(c); if (m) b.tabIndex = -1; small.push([b, c]);
    b.onclick = () => { for (let i = 0; i < 7; i++) if (bit(m ^ mask, i)) kick(i); mask = m; hept(); if (!wide()) seven.el.scrollIntoView({ block: 'center', behavior: calm.matches ? 'auto' : 'smooth' }); };
    b.onkeydown = e => { const w = wide() ? 16 : 8, d = { ArrowRight: 1, ArrowLeft: -1, ArrowDown: w, ArrowUp: -w }[e.key]; if (d) { e.preventDefault(); const x = small[mod(m + d, 128)][0]; small.forEach(y => y[0].tabIndex = -1); x.tabIndex = 0; x.focus(); } };
  }
  wall.append(...small.map(x => x[0]));
  const minis = () => small.forEach(([, c], m) => { const g = c.getContext('2d'), p = [0, 1, 2, 3, 4, 5, 6].map(i => on(88, 88, i / 7, 29)), l = C.LINES[C.trap(i => bit(m, i))]; g.clearRect(0, 0, 88, 88); g.fillStyle = col2(bit(m, l[0])); poly(g, l.map(i => p[i])); g.fill(); p.forEach((q, i) => dot(g, q, 6.6, col2(bit(m, i)))); });
  new IntersectionObserver((L, o) => { if (L.some(e => e.isIntersecting)) { o.disconnect(); minis(); onTheme(minis); } }, { rootMargin: '60% 0px' }).observe(wall);
  let chosen = null;
  function hept() {
    if (chosen) chosen.setAttribute('aria-pressed', 'false'); chosen = small[mask][0]; chosen.setAttribute('aria-pressed', 'true'); pins.b.forEach((b, i) => b.setAttribute('aria-label', `Point ${i + 1}, ${bit(mask, i) ? 'gold' : 'blue'}`)); seven.wake();
    const k = mono(mask).filter(Boolean).length; words($('#hsay'), k === 1 ? '{0} of the 7 triangles has three matching corners. Press a point to change its colour.' : '{0} of the 7 triangles have three matching corners. Press a point to change its colour.', k);
  }
  hept();

  /* ---- 3. map of shapes ---- */
  const S3 = Math.sqrt(3), FULL = { x: .5, y: S3 / 4 }, view = { ...FULL, k: 1 }, goal = { ...view }, pace = { x: 0, y: 0, k: 0 };   /* unit triangle, y up */
  let shape = { a: Math.round(M * .19), b: Math.round(M * .23) }, spin = 0, info; const vis = { ...shape };
  /* the land is a stack of paper steps: step t needs 2t stripes. Light falls from the upper left */
  const LAND = { light: ['#cfd9f4', '#7f9cf0', '#2447d6', '#13825a', '#f4ae12', '#e2412b', '#7a1f3d'], dark: ['#33406e', '#4a6cf5', '#2f8fc4', '#23a274', '#fbbb2a', '#ee5038', '#f7d9cf'] }, stops = () => LAND[isDark() ? 'dark' : 'light'];
  /* the legend has the same colours. The place of step t on it is the logarithm of t */
  const key = $('#ramp'), legend = () => { key.style.background = `linear-gradient(90deg,${stops().join()})`; if (land) land.stops = stops().map(s => [1, 3, 5].map(i => parseInt(s.slice(i, i + 2), 16))); }; let map = null, land = null;
  /* no arc is shorter than EDGE: thinner triangles are nearly lines, and their stripes too fine to see. This strip is the edge of the map, and it grows as one comes near */
  const EDGE = .004, FAR = 100, rim = e => [[1 - 2 * e, e], [e, 1 - 2 * e], [e, e]].map(p => toPx(...p));
  /* in red, the shapes that nothing beats: each of the four has six places, one for every order of its arcs */
  const RED = C.SPECIAL.flatMap(({ g, n }) => [[0, 1], [0, 2], [1, 0], [1, 2], [2, 0], [2, 1]].map(([i, j]) => [g[i] / n, g[j] / n]));
  /* screen <-> shape: corner A top, B left, C right */
  const scale = () => map.w * .94 * view.k;
  const toXY = (px, py) => [view.x + (px - map.w / 2) / scale(), view.y - (py - map.h * .5) / scale()];
  const toPx = (a, b) => { const c = 1 - a - b, x = c + a / 2, y = a * S3 / 2; return [map.w / 2 + (x - view.x) * scale(), map.h * .5 - (y - view.y) * scale()]; };
  const toAB = (x, y) => { const a = y / (S3 / 2), c = x - a / 2; return [a, 1 - a - c]; };

  /* the view goes to its goal and arrives gently, at the same pace on any screen, and keeps its speed when the goal changes. Near and far are felt in
     proportions, so it is the logarithm of k that moves; the middle follows it so that every point of the map crosses the window in a straight line */
  const soft = (x, v, dt) => { const W = 9, a = (v + W * x) * dt, e = Math.exp(-W * dt); return [(x + a) * e, (v - W * a) * e]; };
  function travel(dt) {
    if (calm.matches) { Object.assign(view, goal); return false; }
    const far = Math.log(view.k / goal.k), X = view.x - goal.x, Y = view.y - goal.y; if (!far && !X && !Y) return false;
    if (far) {
      const [z, v] = soft(far, pace.k, dt), was = 1 / view.k - 1 / goal.k; pace.x = pace.y = 0; if (Math.abs(z) < .001 || z * far < 0) { Object.assign(view, goal); pace.k = 0; return false; }
      pace.k = v; view.k = goal.k * Math.exp(z); const u = (1 / view.k - 1 / goal.k) / was; view.x = goal.x + X * u; view.y = goal.y + Y * u; return true;
    }
    const [x, vx] = soft(X, pace.x, dt), [y, vy] = soft(Y, pace.y, dt); if (Math.hypot(x, y) * scale() < .1 && Math.hypot(vx, vy) * scale() < 4) { Object.assign(view, goal); pace.x = pace.y = 0; return false; }
    view.x = goal.x + x; view.y = goal.y + y; pace.x = vx; pace.y = vy; return true;
  }
  /* the chosen shape slides to its new place, and stays under a hand that drags it. The map, the triangle and the wound triangle all follow it:
     the first of them that is drawn in a frame moves it */
  let slid = 0, drag = false;
  function slide(t, dt) { if (t !== slid) { slid = t; const e = map && map.w ? .3 * M / scale() : 12; for (const i of ['a', 'b']) vis[i] = follow(vis[i], shape[i], dt, drag ? 60 : 16, e); } return vis.a !== shape.a || vis.b !== shape.b; }
  function drawMap(g, w, h, t, dt) {
    const far = travel(dt), slides = slide(t, dt), s = scale(), wide = Math.max(EDGE, 4 / S3 / s), end = wide / 2; land.paint(g, { w, h, d: map.d, x: view.x, y: view.y, s, inset: end * S3 / 2 * s }, far); let busy = slides || far;
    /* the diameters are the sides of the triangle in the middle. They end where the map does */
    { const L = [[0, .5], [.5, 0], [.5, .5]].map(p => toPx(...p)); g.save(); poly(g, rim(end)); g.clip(); g.lineJoin = 'round'; for (const [c, l] of [[P.paper, 5], [P.red, 2.5]]) { poly(g, L); g.strokeStyle = c; g.lineWidth = l; g.stroke(); } g.restore(); }
    const O = rim(0), I = rim(wide), r = Math.min(7.5, .0155 * s), dots = RED.map(p => toPx(...p)), p = toPx(vis.a / M, vis.b / M); edge(g, w, h, O, I); for (const [c, q] of [[P.paper, r], [P.red, r * .73]]) for (const d of dots) dot(g, d, q, c);
    seek(w, h, p, dots, r); busy = name(g, w, h, O, I, far, dt) || busy; return lens(g, w, h, p, dt) || busy;
  }
  function edge(g, w, h, O, I) {
    const see = Flat.clamp((EDGE * S3 / 2 * scale() - 4) / 12); g.save(); g.beginPath(); for (const L of [O, I]) { L.forEach((p, i) => i ? g.lineTo(...p) : g.moveTo(...p)); g.closePath(); } g.clip('evenodd'); g.fillStyle = see ? P.paper : P.ink; g.fillRect(0, 0, w, h);
    if (see) { g.globalAlpha = .35 * see; g.strokeStyle = P.ink; g.lineWidth = 1; g.beginPath(); for (let x = -h; x < w; x += 9) { g.moveTo(x, h); g.lineTo(x + h, 0); } g.stroke(); } g.restore();
    if (see) { g.strokeStyle = P.ink; g.lineWidth = 3; g.lineJoin = 'miter'; poly(g, I); g.stroke(); }
  }
  /* the name of the edge: along the middle of its strip, as near to the middle of the window as the lens and the corners allow. It makes way while the
     view moves and where the lens needs its place, and comes back when everything rests */
  const NAME = 'Edge of the map: almost a line'; let sign = null, told = 0;
  function name(g, w, h, O, I, far, dt) {
    g.font = '600 15px Schibsted, sans-serif'; const long = g.measureText(NAME).width / 2 + 10, s = scale(), C = lensAt, R = lensAt[2] + 6, thick = EDGE * S3 / 2 * s >= 30;
    /* the middle of the strip along one side, from one corner to the next. A place is a side and a point of the map, so that the name goes with the map */
    const side = i => { const j = (i + 1) % 3, p = [(I[i][0] + O[i][0]) / 2, (I[i][1] + O[i][1]) / 2], v = [(I[j][0] + O[j][0]) / 2 - p[0], (I[j][1] + O[j][1]) / 2 - p[1]], len = Math.hypot(...v); return { p, len, u: [v[0] / len, v[1] / len] }; };
    const place = ({ i, at }) => { const { p, len, u } = side(i), k = at * len; return { q: [p[0] + u[0] * k, p[1] + u[1] * k], u, ends: k > long && k < len - long }; };
    const free = z => { const { q, u, ends } = place(z); if (!thick || !ends) return false; for (let i = -4; i <= 4; i++) { const x = q[0] + u[0] * long * i / 4, y = q[1] + u[1] * long * i / 4; if (x < 14 || x > w - 14 || y < 14 || y > h - 14 || Math.hypot(x - C[0], y - C[1]) < R + 12) return false; } return true; };
    const find = () => { let best = null; if (thick) for (let i = 0; i < 3; i++) { const { p, len, u } = side(i), mid = (w / 2 - p[0]) * u[0] + (h / 2 - p[1]) * u[1]; for (let j = -24; j <= 24; j++) { const z = { i, at: (mid + j * w / 36) / len }, { q } = place(z), miss = Math.hypot(q[0] - w / 2, q[1] - h / 2); if ((!best || miss < best.miss) && free(z)) best = { ...z, miss, k: view.k }; } } return best; };
    /* it keeps its place while that place is good */
    if (calm.matches && sign && sign.k !== view.k) told = 0; if (!far && !told) sign = find(); const to = !far && sign && free(sign) ? 1 : 0; told = follow(told, to, dt, 20, .02);
    if (told && sign) { const { q, u } = place(sign); let r = Math.atan2(u[1], u[0]); if (Math.abs(r) > Math.PI / 2) r -= Math.sign(r) * Math.PI; g.save(); g.globalAlpha = told; g.translate(...q); g.rotate(r); g.fillStyle = P.paper; g.fillRect(-long, -12, long * 2, 24); g.fillStyle = P.ink; g.textAlign = 'center'; g.textBaseline = 'middle'; g.fillText(NAME, 0, 1); g.restore(); }
    return told !== to || !told && !!sign && !far && !free(sign) && !!(sign = find());
  }
  /* the mark, and beside it the triangle it stands for. The lens stands above the mark. Where it would leave the drawing or cover a red point
     it turns around the mark to the nearest place that is free */
  let lean = null, toward = 0, arm = 29, reach = 29, lensAt = [0, 0, 0]; const inside = (w, h, p) => p[0] > 0 && p[0] < w && p[1] > 0 && p[1] < h, size = w => w < 500 ? 23 : 27, put = (w, p, v, far) => on(p[0] * 2, p[1] * 2, v / TAU, size(w) + far);
  function seek(w, h, p, dots, rd) {
    const R = size(w) + 2.5, m = R + 2, near = dots.filter(d => Math.hypot(d[0] - p[0], d[1] - p[1]) < 2 * R + 60), cost = (v, far) => { const [x, y] = put(w, p, v, far); let c = Math.abs(v) * .12 + Math.abs(29 - far) * .02 + (v === toward && far === reach ? 0 : .1) + 9 * (Math.max(0, m - x, x - w + m) + Math.max(0, m - y, y - h + m)); for (const d of near) { const over = R + rd + 2 - Math.hypot(d[0] - x, d[1] - y); if (over > 0) c += .6 + Flat.clamp(over / rd / 2); } return c; };
    if (inside(w, h, p)) { let best = cost(toward, reach); for (const far of [29, 21, 14, 38, 48]) for (let i = -23; i <= 24; i++) { const v = i * TAU / 48, c = cost(v, far); if (c < best) { best = c; toward = v; reach = far; } } } lensAt = [...put(w, p, toward, reach), R];
  }
  function lens(g, w, h, p, dt) {
    const r = size(w), R = r + 2.5, m = R + 2; if (lean === null) { lean = toward; arm = reach; } arm = follow(arm, reach, dt, 12, .1); const gap = mod(toward - lean + TAU / 2, TAU) - TAU / 2; lean = follow(toward - gap, toward, dt, 12, .004);
    let q = put(w, p, lean, arm); if (inside(w, h, p)) q = [Math.max(m, Math.min(w - m, q[0])), Math.max(m, Math.min(h - m, q[1]))];
    const a = vis.a / M, b = vis.b / M, x = (b - a) / 2, L = [x, x + a, x - b].map(v => { const [i, j] = on(0, 0, v, r * .8); return [q[0] + i, q[1] + j]; });
    line(g, p, q, 6, P.paper); line(g, p, q, 2.5, P.ink); dot(g, q, R, P.ink); dot(g, q, r, P.paper); poly(g, L); g.fillStyle = P.ink; g.fill(); g.strokeStyle = P.ink; g.lineWidth = 2; g.lineJoin = 'round'; g.stroke(); dot(g, p, 9, P.paper); dot(g, p, 6.5, P.ink); return lean !== toward || arm !== reach;
  }
  const move = () => { if (map) map.wake(); };
  /* the middle of the window for the chosen shape: the shape itself, and near the edge a little further in, so that the window shows land and not emptiness */
  const centre = k => { const a = shape.a / M, b = shape.b / M, x = 1 - a - b + a / 2, y = a * S3 / 2, X = .5 - x, Y = S3 / 6 - y, far = Math.hypot(X, Y) || 1, u = Math.min(1, .25 / k / far) * Flat.clamp(1 - Math.min(a, b, 1 - a - b) * k * 3); return { x: x + X * u, y: y + Y * u }; };
  const go = to => { Object.assign(goal, to); move(); };
  function zoom(f) { const k = Math.max(1, Math.min(FAR, goal.k * f)); go(k === 1 ? { ...FULL, k } : { ...centre(k), k }); $('#zout').disabled = k === 1; $('#zin').disabled = k === FAR; }
  /* near, the map follows the mark once it is let go: that is how one travels */
  const settle = () => { if (goal.k > 1) go(centre(goal.k)); };
  $('#zin').onclick = () => zoom(2.5); $('#zout').onclick = () => zoom(.4); $('#zout').disabled = true;
  new IntersectionObserver((L, o) => { if (L.some(e => e.isIntersecting)) { o.disconnect(); const el = $('#map'); land = new Terrain(el, move); legend(); map = new Flat(el, drawMap); } }, { rootMargin: '80% 0px' }).observe($('#map'));

  const pc = v => (100 * v / M).toFixed(1).replace(/\.0$/, '');
  function choose(a, b) {
    a = Math.round(a); b = Math.round(b);
    shape = { a, b }; const c = M - a - b, s = [a, b, c].sort((x, y) => x - y), sp = C.SPECIAL.find(q => q.g.every((v, i) => v * M / q.n === s[i])), half = s[2] * 2 === M;
    const t = sp || half ? 0 : C.winding(a, b, c); info = { a, b, c, t, sp, half, n: 0 };
    if (sp && sp.n !== 7) { info.poly = C.dodge(sp.n, sp.g); info.n = sp.n; }
    if (half) info.t0 = 1; words($('#arcs'), 'Arcs between its corners: {0} % of the circle', s.map(pc).join(' · '));
    const n = (2 * t).toLocaleString('en-US'), tell = (win, say, ...v) => { words($('#mwin'), win, n); words($(t ? '#mwhy' : '#msay'), say, ...v); $('#beaten').hidden = !t; $('#msay').hidden = !!t; }; key.firstElementChild.hidden = !t; if (t) key.style.setProperty('--at', Math.min(1, Math.log2(t) / Terrain.TOP));
    if (t) tell('{0} stripes beat this triangle', t === 1 ? 'Why? The centre of the circle is inside the triangle, so no half of the circle can hold all three corners. Two halves are enough.' : 'Why? Wind the circle {0} times around this small one. Now the centre is inside the triangle, so no half can hold all three corners. Unwound, the two halves are the {1} stripes.', t, n);
    else if (sp && sp.n === 7) tell('Nothing beats this triangle', 'It is the one from the top of the page. Here are its seven copies on seven points. At every moment one of them has three corners of one colour, and it is filled in.');
    else tell('Nothing beats this triangle safely', (half ? 'One side is a diameter. ' : 'Its arcs are in the ratio {0}. ') + 'This painting dodges every exact copy, but only just. Move the corners a tiny amount near a colour change and all three match. No painting keeps a safe distance.', sp && sp.g.join(' : '));
    move(); redraw();
  }
  function pointer(e) {
    const r = map.el.getBoundingClientRect(), px = Flat.clamp((e.clientX - r.left) / r.width) * r.width, py = Flat.clamp((e.clientY - r.top) / r.height) * r.height; let [a, b] = toAB(...toXY(px, py));
    /* the nearest red point, where a hand is close to it */
    let near = e.pointerType === 'touch' ? 13 : 9, red = null; for (const q of RED) { const p = toPx(...q), d = Math.hypot(p[0] - px, p[1] - py); if (d < near) { near = d; red = q; } } if (red) return choose(red[0] * M, red[1] * M);
    const tol = 4 / scale(); if (Math.abs(a - .5) < tol) a = .5; else if (Math.abs(b - .5) < tol) b = .5; else if (Math.abs(a + b - .5) < tol) b = .5 - a;
    pick(a, b);
  }
  /* on the line of the diameters it stays there */
  function pick(a, b) { const half = a + b === .5; [a, b] = C.within(a, b, EDGE); a = Math.round(a * M); choose(a, half ? M / 2 - a : b * M); }
  const plane = $('#map'); let grip = false; plane.addEventListener('pointerdown', e => { if (e.button || !map || !map.w) return; plane.setPointerCapture(e.pointerId); pointer(e); grip = true; }); plane.addEventListener('pointermove', e => { if (!grip) return; drag = true; pointer(e); }); for (const t of ['pointerup', 'pointercancel', 'lostpointercapture']) plane.addEventListener(t, () => { if (grip) settle(); grip = drag = false; });
  plane.addEventListener('keydown', e => { const s = Math.max(1, Math.round(M / 160 / view.k)), d = { ArrowUp: [2 * s, -s], ArrowDown: [-2 * s, s], ArrowLeft: [0, s], ArrowRight: [0, -s] }[e.key]; if (d) { e.preventDefault(); pick((shape.a + d[0]) / M, (shape.b + d[1]) / M); settle(); } });
  for (const [txt, a, b] of [...C.SPECIAL.map(({ g, n }) => [g.join(' : '), g[2] * M / n, g[1] * M / n]), ['With a diameter', M / 2, M * .3]]) { const b_ = document.createElement('button'); b_.type = 'button'; b_.className = 'btn line'; b_.textContent = txt; b_.onclick = () => { choose(a, b); if (goal.k > 1) zoom(1); }; $('#pick').append(b_); }

  /* the painting that beats the chosen shape, and the same three corners after winding */
  let colour;
  const trio = (g, w, h, R, p, c) => { const L = p.map(q => on(w, h, q / M, R * .7)); poly(g, L); g.strokeStyle = P.ink; g.lineWidth = R * .026; g.lineJoin = 'round'; g.stroke(); L.forEach((q, i) => { dot(g, q, R * .092, P.paper); dot(g, q, R * .072, col2(c(p[i]))); }); };
  const beat = new Ring($('#beat'), (g, w, h, R, dt, now) => {
    if (!info) return; slide(now, dt); const t = info.t || info.t0; if (!calm.matches) spin = (spin + dt * Math.min(.03, .16 / (t || 1))) % 1; const x = Math.floor(spin * M);
    if (info.sp && info.sp.n === 7) return void Ring.seven(g, w, h, R, spin, i => colour(x + i * M / 7), C.trap(i => colour(x + i * M / 7)));
    trio(g, w, h, R, [x, x + vis.a, x + vis.a + vis.b], colour);
  }, { spin: true, pad: 8 });
  let was = null, now3 = [0, 0, 0], since = 0; const near = (a, b) => mod(b - a + M / 2, M) - M / 2;
  const wind = new Ring($('#wind'), (g, w, h, R, dt, t) => { if (!info || !info.t) return; const x = Math.floor(spin * M), u = was && !calm.matches ? ease((t - since) / 420) : 1, L = [x, x + info.a, x + info.a + info.b].map(q => info.t * (q % M) % M); now3 = L.map((q, i) => u < 1 ? mod(was[i] + near(was[i], q) * u, M) : q); trio(g, w, h, R, now3, q => 2 * mod(q, M) < M ? 0 : 1); dot(g, [w / 2, h / 2], R * .04, P.red); }, { spin: true, pad: 5 });
  wind.set(Array.from({ length: 120 }, (_, i) => i < 60 ? 0 : 1));
  function redraw() {
    const t = info.t || info.t0; let c;
    if (t) { const n = 2 * t, m = n * Math.ceil(120 / n); colour = p => C.stripe(t, p); c = Array.from({ length: m }, (_, i) => Math.floor((i + .5) * n / m) % 2); }
    else if (info.poly) { const n = info.n, m = n * Math.ceil(120 / n), poly = info.poly; colour = p => poly[Math.floor(mod(p, M) * n / M) % n]; c = Array.from({ length: m }, (_, i) => poly[Math.floor((i + .5) * n / m)]); }
    else { colour = tile; c = paint; }
    was = now3; since = performance.now(); beat.set(c); wind.wake();
  }
  legend(); onTheme(() => { legend(); move(); });
  window.__circle = { view, goal, vis, RED, rim, toPx, EDGE, get map() { return map; }, get land() { return land; }, get lens() { return lensAt; }, get shape() { return shape; }, get sign() { return !!told && !!sign; }, get still() { return !!map && !map.raf; } };
  choose(shape.a, shape.b);
})();
