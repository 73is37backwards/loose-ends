/* A proof as a mobile. Every piece is a theorem of the Lean proof of Zelinsky's Conjecture 56, and every thread says that one needs the other. */
(async () => {
  'use strict';
  const { P, clamp, mix, swing, dot, TAU } = Flat, calm = Shell.calm, $ = s => document.querySelector(s), R = Race, root = Math.sqrt, fl = Math.floor;
  const is = (n, one, more) => n === 1 ? one : more;

  /* ---- the pieces. x, y: where they hang, y down from Mathlib; on: what holds them ---- */
  const N = {
    odd_ref_square: { x: -.74, y: .42, r: .052, c: 'sun', on: [], t: 'An odd gold number is a square.',
      say: n => n % 2 && R.gold[n] ? ['{0} is odd and gold, and it is {1} × {1}.', n, root(n)] : ['{0} is not odd and gold, so this says nothing about it.', n] },
    ref_shape: { x: -.74, y: .88, r: .062, c: 'sun', on: ['odd_ref_square'], t: 'A gold number is a multiple of 4, a square, or twice a square.',
      say: n => !R.gold[n] ? ['{0} is not gold, so this says nothing about it.', n] : n % 4 === 0 ? ['{0} is gold, and it is 4 × {1}.', n, n / 4] : R.square(n) ? ['{0} is gold, and it is {1} × {1}.', n, root(n)] : ['{0} is gold, and it is twice {1}, a square.', n, n / 2] },
    ref_upper: { x: -.74, y: 1.3, r: .108, c: 'sun', on: ['ref_shape'], t: 'Gold has little room.',
      say: n => [`Up to {0} there ${is(R.T[n], 'is', 'are')} {1} gold. The proof leaves room for {2}.`, n, R.T[n], R.roof(n)] },
    ref_mono: { x: -.38, y: .42, r: .052, c: 'sun', q: 1, on: [], t: 'The count of gold never goes down.',
      say: n => ['It is {0} up to {1}, and {2} up to {3}.', R.T[n - 1], n - 1, R.T[n], n] },
    anti_mono: { x: -.14, y: .42, r: .052, c: 'blue', q: 1, on: [], t: 'The count of blue never goes down.',
      say: n => ['It is {0} up to {1}, and {2} up to {3}.', R.A[n - 1], n - 1, R.A[n], n] },
    compare_interval: { x: -.26, y: .88, r: .058, c: 'ink', q: 1, on: ['ref_mono', 'anti_mono'], t: 'So one count is good for a whole stretch.',
      say: n => { const s = [[4, 7], [8, 11], [12, 17], [18, 55], [56, 227], [228, 441]].find(([, b]) => n <= b); return s ? ['Up to {0} there are {1} blue, and up to {2} only {3} gold. So blue is ahead from {0} to {2}.', s[0], R.A[s[0]], s[1], R.T[s[1]]] : ['{0} is past 441, where the proof no longer counts.', n]; } },
    finite_comparison: { x: -.26, y: 1.3, r: .098, c: 'ink', q: 1, on: ['compare_interval'], t: 'From 4 to 441, blue is ahead.',
      say: n => n > 441 ? ['{0} is past 441, where the proof no longer counts.', n] : ['Up to {0} there are {1} blue and {2} gold. Six counts settle all the numbers to 441.', n, R.A[n], R.T[n]] },
    odd_squarefree_anti: { x: .16, y: .42, r: .052, c: 'blue', on: [], t: 'An odd number with no repeated prime is blue.',
      say: n => R.sure(n) ? ['{0} is one of them. It has {1} divisors, a power of two, and it is blue.', n, R.tau[n]] : n % 2 ? ['{0} repeats a prime, so this says nothing about it.', n] : ['{0} is even, so this says nothing about it.', n] },
    odd_bad_cover: { x: .16, y: .88, r: .062, c: 'blue', on: ['odd_squarefree_anti'], t: 'So an odd number is blue, or an odd square divides it.',
      say: n => { if (n % 2 === 0) return ['{0} is even, so this says nothing about it.', n]; for (let d = 3; d * d <= n; d += 2) if (n % (d * d) === 0) return ['{0} is {1} × {2}, and {1} is an odd square.', n, d * d, n / d / d]; return ['No odd square above 1 divides {0}, and it is blue.', n]; } },
    oddCount: { x: .64, y: .38, r: .052, c: 'blue', on: [], t: 'Half of the numbers are odd.',
      say: n => ['Up to {0} there are {1} odd numbers.', n, fl((n + 1) / 2)] },
    bad_card_nat: { x: .42, y: .68, r: .052, c: 'blue', on: ['oddCount'], t: 'Few odd numbers are multiples of a given odd square.',
      say: n => [`Take 9. Up to {0} there ${is(fl((fl(n / 9) + 1) / 2), 'is', 'are')} {1} odd ${is(fl((fl(n / 9) + 1) / 2), 'multiple', 'multiples')} of 9.`, n, fl((fl(n / 9) + 1) / 2)] },
    bad_card_rat: { x: .42, y: .98, r: .058, c: 'blue', on: ['bad_card_nat'], t: 'The same, in a form that can be added up.',
      say: n => ['For 9 and the numbers up to {0}, it gives at most {1}.', n, +(n / 16 + .5).toFixed(2)] },
    reciprocal_telescopes: { x: .92, y: .42, r: .052, c: 'blue', on: [], t: 'A long sum that shrinks to one term.',
      say: n => ['With {0} terms, all cancel but two: 1 − 1/{1}.', fl(root(n)), fl(root(n)) + 1] },
    anti_lower: { x: .52, y: 1.3, r: .108, c: 'blue', on: ['odd_bad_cover', 'bad_card_rat', 'oddCount', 'reciprocal_telescopes'], t: 'Blue has plenty.',
      say: n => ['Up to {0} there are {1} blue. The proof promises at least {2}.', n, R.A[n], Math.max(0, Math.ceil(R.floor(n)))] },
    /* where the three are put together: it is part of the claim */ knot: { x: -.02, y: 1.66, r: .014, c: 'ink', on: ['ref_upper', 'finite_comparison', 'anti_lower'] },
    conjecture56: { x: -.02, y: 2.05, r: .155, c: 'blue', on: ['knot'], t: 'From 4 on, blue is always ahead.',
      say: n => ['Up to {0} there are {1} blue and {2} gold.', n, R.A[n], R.T[n]] }
  };
  const ids = Object.keys(N), CLAIM = N.conjecture56, L = ids.map(k => N[k]), users = {}; ids.forEach((k, i) => { const p = N[k]; Object.assign(p, { id: k, i, o: { x: 0, v: 0 }, q2: { x: 0, v: 0 }, a: 0, st: 'hangs', dx: 0, dy: 0, size: { x: 1, v: 0 } }); users[k] = ids.filter(u => N[u].on.includes(k)).map(u => N[u]); });
  /* the rank from the top, to fall and to come back in order */
  const rank = p => p.on.length ? 1 + Math.max(...p.on.map(k => rank(N[k]))) : 0; L.forEach(p => p.rank = rank(p));
  /* threads: a holds b. What has no other hold hangs from Mathlib */
  const T = L.flatMap(p => p.on.length ? p.on.map(k => ({ a: N[k], b: p })) : [{ a: null, b: p }]).map(t => Object.assign(t, { hum: 0, hv: 0, rope: null, ends: null, tie: null }));
  const NAILS = [['propext', -.6], ['Classical.choice', .09], ['Quot.sound', .78]], BAR = [-.9, 1.08], NAIL = -.36;

  /* ---- the eye. Each scene shows more of what is above ---- */
  const TOP = -.52, LOW = 2.21, CUT = .775, cam = { k: { x: 0, v: 0 }, s: 300, x: 0, y: 1 }; let W = 0, H = 0, side = true, goal = 0, sel = N.ref_shape, with_ = 441, pulled = 0, drag = null, over = null, overT = null, mouse = null;
  const box = () => side ? [Math.max(W * .42, 480), W - Math.max(24, (W - 1400) / 2)] : [16, W - 16];
  /* the cover: the result alone. Then what holds it, cut in the gap between two rows. Then all of it, with air above and below */
  const view = k => {
    const [a, c] = box(), bw = c - a, cx = (a + c) / 2; if (k === 0) { const cy = H * (side ? .54 : .56); return { s: Math.max((cy + 12) / .39, Math.min(bw * .26, 200) / CLAIM.r), x: CLAIM.x, y: CLAIM.y, cx, cy }; }
    if (k === 1) { const s = Math.min(bw / 2.04, H * .9 / (LOW - CUT)); return { s, x: .09, y: 1.5, cx, cy: (1.5 - CUT) * s }; } return { s: Math.min(bw / 2.04, H * .86 / (LOW - TOP)), x: .09, y: (TOP + LOW) / 2, cx, cy: H * .48 };
  };
  const look = () => { const k = Math.max(0, Math.min(4, cam.k.x)), i = Math.min(3, Math.floor(k)), u = k - i, a = view(i), b = view(i + 1), s = a.s * Math.pow(b.s / a.s, u), /* what is nearer moves faster: the place goes with the size */ w = Math.abs(a.s - b.s) < .01 ? u : (1 / a.s - 1 / s) / (1 / a.s - 1 / b.s); Object.assign(cam, { s, x: mix(a.x, b.x, w), y: mix(a.y, b.y, w), cx: mix(a.cx, b.cx, w), cy: mix(a.cy, b.cy, w) }); };
  const X = x => cam.cx + (x - cam.x) * cam.s, Y = y => cam.cy + (y - cam.y) * cam.s, at = p => [p.x + p.o.x + p.dx, p.y + p.q2.x + p.dy], up = t => t.a ? at(t.a) : [t.b.x, 0];

  /* ---- ropes: a chain of points that keep their distance. p, q: what holds each end, or null ---- */
  const G = 3.6, M = 12;
  const rope = (from, to, p, q, len = null) => { const n = M, S = []; for (let i = 0; i <= n; i++) S.push({ x: mix(from[0], to[0], i / n), y: mix(from[1], to[1], i / n), px: mix(from[0], to[0], i / n), py: mix(from[1], to[1], i / n) }); return { S, p, q, d: (len ?? Math.hypot(to[0] - from[0], to[1] - from[1])) / n, calm: 0 }; };
  function swingRope(r, dt) {
    const S = r.S, n = S.length - 1, k = Math.pow(.32, dt); let move = 0; for (const s of S) { const vx = (s.x - s.px) * k, vy = (s.y - s.py) * k; move = Math.max(move, Math.abs(vx) + Math.abs(vy)); s.px = s.x; s.py = s.y; s.x += vx; s.y += vy + G * dt * dt; }
    /* untested: two points of a thread are never at the same place */
    for (let j = 0; j < 14; j++) { const pin = (s, h) => { if (h) [s.x, s.y] = h(); }; pin(S[0], r.p); pin(S[n], r.q); for (let i = 0; i < n; i++) { const a = S[i], b = S[i + 1], x = b.x - a.x, y = b.y - a.y, d = Math.hypot(x, y) || 1e-6, e = (d - r.d) / d; /* a thread can be slack, never longer */ if (d < r.d * .9 && (r.p && r.q)) continue; const wa = i === 0 && r.p ? 0 : i + 1 === n && r.q ? 1 : .5; a.x += x * e * wa; a.y += y * e * wa; b.x -= x * e * (1 - wa); b.y -= y * e * (1 - wa); } }
    return move > .00025;
  }

  /* ---- cutting. A piece that loses one thread cannot be held by the others: they give way, and it falls, and with it all that hung from it ---- */
  let falls = [], clock = 0, cutBy = null, mending = false;
  const held = p => p.st === 'hangs';
  function cut(t, u = .5) {
    if (mending || t.rope || !held(t.b) || t.a && !held(t.a)) return; const a = up(t), b = at(t.b), m = [mix(a[0], b[0], u), mix(a[1], b[1], u)], kick = t.hv >= 0 ? .012 : -.012;
    t.rope = rope(a, m, () => up(t), null); t.rope.S.at(-1).px -= kick; t.ends = rope(m, b, null, () => at(t.b)); t.ends.S[0].px += kick; t.loose = true; over = overT = null;
    const D = new Map([[t.b, 0]]), Q = [t.b]; while (Q.length) { const p = Q.shift(); for (const w of users[p.id]) if (held(w) && !D.has(w)) { D.set(w, D.get(p) + 1); Q.push(w); } }
    for (const [p, d] of D) falls.push({ p, when: clock + .16 + d * .2, spin: ((p.i * 37) % 11 / 5 - 1) * 2.4, side: ((p.i * 53) % 7 / 3 - 1) * .16 }); cutBy = t;
    if (calm.matches) { t.ends = null; for (const { p } of falls) go(p, 0, 0); for (const x of T) if (x.rope) x.rope.S.forEach((s, i) => { s.x = s.px = up(x)[0]; s.y = s.py = up(x)[1] + x.rope.d * i; }); }
    tell(); wake();
  }
  function go(p, spin, side) {
    falls = falls.filter(f => f.p !== p); if (p.st !== 'hangs') return; p.st = 'falls'; p.vx = side; p.vy = .05; p.va = spin;
    /* untested: what holds a piece has fallen before it, and has already taken the thread */
    for (const t of T) { if (t.b === p && !t.rope) { const a = up(t), b = at(p); if (!t.a || held(t.a)) { t.rope = rope(a, b, () => up(t), null); t.loose = true; } else t.rope = rope(a, b, null, () => at(p)); } if (t.a === p && !t.rope) t.rope = rope(at(p), at(t.b), () => at(p), () => at(t.b)); else if (t.a === p && t.loose) { t.loose = false; } }
    if (calm.matches) { p.st = 'gone'; p.dy = 3; }
  }
  /* what still hangs is still proved */
  function tell(whole_ = false) {
    const D = new Set(whole_ ? [] : falls.map(f => f.p).concat(L.filter(p => !held(p)))), n = D.size - D.has(N.knot), f = !D.has(N.finite_comparison), far = !D.has(N.ref_upper) && !D.has(N.anti_lower);
    Shell.count($('#hang'), 15 - n); $('#tie').disabled = !n;
    Shell.words($('#fell'), !n ? 'All of it holds: blue is ahead from 4 on.' : f && far ? 'The three facts still hang, but nothing puts them together.' : f ? 'What still hangs is still proved: blue is ahead from 4 to 441. After that, this proof says nothing.' : far ? 'What still hangs is still proved: blue is ahead from 442 on. Before that, this proof says nothing.' : 'Nothing that still hangs says who is ahead.');
  }
  /* tied again: each thread goes down for its piece and brings it up, from the top to the claim */
  function tie() {
    if (mending) return; falls = []; const D = L.filter(p => !held(p)).sort((a, b) => a.rank - b.rank); const seen = [...new Set(D.map(p => p.rank))]; if (!D.length) { for (const t of T) { t.rope = t.ends = null; t.loose = false; } return tell(); }
    mending = true; for (const p of D) { p.st = 'comes'; p.t = -seen.indexOf(p.rank) * .34; p.dx = 0; p.dy = 2.7 - p.y + .5; p.a = 0; p.o.x = p.o.v = p.q2.x = p.q2.v = 0; }
    for (const t of T) { if (t.rope || !held(t.b)) { const e = t.rope && t.loose ? t.rope.S.at(-1) : null; t.tie = e ? [e.x, e.y] : null; t.rope = t.ends = null; t.loose = false; } } if (calm.matches) { for (const p of D) { p.st = 'hangs'; p.dx = p.dy = 0; } mending = false; } tell(true); wake();
  }

  /* ---- one step ---- */
  /* a view that leaves slowly and arrives slowly, however often it is asked to go elsewhere */
  const ease = (o, to, dt, w) => { if (calm.matches) { o.x = to; o.v = 0; return false; } for (let i = 0; i < 4; i++) { o.v += ((to - o.x) * w * w - 2 * w * o.v) * dt / 4; o.x += o.v * dt / 4; } if (Math.abs(to - o.x) + Math.abs(o.v) > .0008) return true; o.x = to; o.v = 0; return false; };
  function move(dt) {
    let busy = false; clock += dt; const to = Math.min(4, goal + (drag && goal < 3 ? clamp(pulled / 420) * .7 : 0)); busy = ease(cam.k, to, dt, drag ? 8 : 3.6) || busy; look();
    /* the claim follows the hand and drags along what holds it, less and less towards the top */
    const px = 1 / cam.s, rub = v => v / (1 + Math.abs(v) / 150) * px; for (const p of [...L].reverse()) {
      if (!held(p)) continue; const U = users[p.id].filter(held); let ox, oy; if (p === CLAIM) { ox = drag ? rub(drag.x) : 0; oy = drag ? rub(drag.y) * (goal >= 3 ? .42 : .3) : 0; } else { ox = U.reduce((s, u) => s + u.o.x, 0) / (U.length || 1) * .46; oy = U.reduce((s, u) => s + u.q2.x, 0) / (U.length || 1) * .5; }
      const S = (o, to) => { if (calm.matches) { o.x = to; o.v = 0; return false; } o.v += ((to - o.x) * 150 - o.v * 11) * dt; o.x += o.v * dt; return Math.abs(to - o.x) > 2e-4 || Math.abs(o.v) > 2e-3; }; busy = S(p.o, ox) || busy; busy = S(p.q2, oy) || busy; busy = Flat.glide(p.size, p === over || goal === 2 && p === sel ? 1.12 : 1, dt, 16, .002) || busy;
    }
    for (const t of T) if (Math.abs(t.hum) > .1 || Math.abs(t.hv) > 2) { t.hv += (-t.hum * 2600 - t.hv * 5.5) * dt; t.hum += t.hv * dt; busy = true; } else t.hum = t.hv = 0;
    for (const f of [...falls]) { busy = true; if (clock >= f.when) go(f.p, f.spin, f.side); }
    const low = cam.y + (H - cam.cy) / cam.s + .4; let back = 0; for (const p of L) { if (p.st === 'falls') { busy = true; p.vy += G * dt; p.dx += p.vx * dt; p.dy += p.vy * dt; p.a += p.va * dt; if (p.y + p.dy > low) p.st = 'gone'; } if (p.st === 'comes') { busy = true; p.t += dt; const u = clamp((p.t - .3) / .78), h = 2.7 - p.y + .5; p.dy = h * (1 - Flat.out(u)); if (u >= 1) { p.st = 'hangs'; p.dy = 0; p.q2.v = -.05; } else back++; } }
    if (mending && !back) { mending = false; for (const t of T) t.tie = null; }
    /* with less motion a cut thread hangs still from the start */ if (!calm.matches) for (const t of T) for (const k of ['rope', 'ends']) { const r = t[k]; if (!r || r.off) continue; for (let i = 0; i < 2; i++) busy = swingRope(r, dt / 2) || busy; if (!t.loose || k === 'ends') if (r.S.every(s => s.y > low)) t[k] = k === 'rope' && t.b.st !== 'hangs' ? { ...r, off: true, S: [] } : null; }
    return busy;
  }

  /* ---- drawing ---- */
  const C = c => P[c], square = (g, x, y, r, a) => { g.save(); g.translate(x, y); g.rotate(a); g.fillRect(-r, -r, 2 * r, 2 * r); g.restore(); };
  function thread(g, S, c, w) { if (S.length < 2) return; g.strokeStyle = c; g.lineWidth = w; g.lineJoin = g.lineCap = 'round'; g.beginPath(); g.moveTo(X(S[0].x), Y(S[0].y)); for (let i = 1; i < S.length - 1; i++) g.quadraticCurveTo(X(S[i].x), Y(S[i].y), X((S[i].x + S[i + 1].x) / 2), Y((S[i].y + S[i + 1].y) / 2)); g.lineTo(X(S.at(-1).x), Y(S.at(-1).y)); g.stroke(); }
  /* the threads that hold a piece, up to the top, when it is pointed at */
  const above = p => { const A = new Set(), Q = [p]; while (Q.length) { const x = Q.pop(); for (const t of T) if (t.b === x && !A.has(t)) { A.add(t); if (t.a) Q.push(t.a); } } return A; };
  function draw(g, w, h, now, dt) {
    W = w; H = h; side = innerWidth > 860 || innerHeight < 500; const busy = move(dt), wide = Math.max(1.6, Math.min(2.6, cam.s * .0068)), lit = drag ? above(CLAIM) : over && !drag ? above(over) : goal === 2 ? above(sel) : null, bar = up({ b: L[0] })[1];
    /* Mathlib and its nails */ g.strokeStyle = P.ink; g.lineCap = 'butt'; for (const [name, x] of NAILS) { g.lineWidth = wide; g.beginPath(); g.moveTo(X(x), Y(NAIL)); g.lineTo(X(x), Y(0)); g.stroke(); dot(g, [X(x), Y(NAIL)], Math.max(4, .022 * cam.s), P.ink); if (cam.s > 215) { g.globalAlpha = clamp(cam.k.x * 2 - 2.6); if (g.globalAlpha) { g.fillStyle = P.ink; g.font = '600 14px ui-monospace,Menlo,monospace'; g.textAlign = 'center'; g.fillText(name, X(x), Y(NAIL) - 20); } g.globalAlpha = 1; } }
    g.fillStyle = P.ink; g.fillRect(X(BAR[0]), Y(bar) - Math.max(3, .014 * cam.s), X(BAR[1]) - X(BAR[0]), Math.max(6, .028 * cam.s));
    for (const t of T) {
      if (t.rope) { if (!t.rope.off) thread(g, t.rope.S, t.loose ? P.red : P.ink, t.loose ? wide * 1.35 : wide); if (t.loose && t.rope.S.length) { const e = t.rope.S.at(-1); dot(g, [X(e.x), Y(e.y)], wide * 1.9, P.red); } if (t.ends) thread(g, t.ends.S, P.ink, wide); continue; }
      const a = up(t); let b = at(t.b); if (t.b.st === 'gone' || t.b.st === 'falls') continue; let sag = 0; if (t.b.st === 'comes') { if (t.b.t <= 0) { if (!t.tie) continue; b = t.tie; } else { const u = swing(t.b.t / .3), s = t.tie || a; b = [mix(s[0], b[0], u), mix(s[1], b[1], u)]; sag = (1 - u) * .04; } if (t.a && t.a.st === 'comes' && t.a.t <= 0) continue; }
      const on = overT === t, ax = X(a[0]), ay = Y(a[1]), bx = X(b[0]), by = Y(b[1]), l = Math.hypot(bx - ax, by - ay) || 1, nx = -(by - ay) / l, ny = (bx - ax) / l; g.strokeStyle = P.ink; g.globalAlpha = lit && !lit.has(t) ? .34 : 1; g.lineWidth = on ? wide * 1.9 : lit && lit.has(t) ? wide * 1.3 : wide; g.lineCap = 'butt'; g.beginPath(); g.moveTo(ax, ay); g.quadraticCurveTo((ax + bx) / 2 + nx * (t.hum + sag * cam.s) * 2, (ay + by) / 2 + ny * (t.hum + sag * cam.s) * 2, bx, by); g.stroke(); g.globalAlpha = 1;
    }
    for (const p of L) {
      if (p.st === 'gone' || p.st === 'comes' && p.t <= 0) continue; const [x, y] = at(p), r = p.r * cam.s * p.size.x, sx = X(x), sy = Y(y); if (sy < -r || sy > h + r) continue; g.fillStyle = C(p.c); if (p.q) square(g, sx, sy, r * .9, p.a); else dot(g, [sx, sy], r, C(p.c)); if (p === CLAIM) dot(g, [sx, sy], r * root(R.T[441] / R.A[441]), P.sun);
      if (goal === 2 && p === sel) { g.strokeStyle = P.ink; g.lineWidth = 3; if (p.q) g.strokeRect(sx - r * .9 - 6, sy - r * .9 - 6, r * 1.8 + 12, r * 1.8 + 12); else { g.beginPath(); g.arc(sx, sy, r + 6, 0, TAU); g.stroke(); } }
    }
    return busy;
  }
  const stage = $('#mobile'), flat = new Flat(stage, draw), wake = () => flat.wake();

  /* ---- hands ---- */
  const pos = e => { const r = stage.getBoundingClientRect(); return [e.clientX - r.left, e.clientY - r.top]; };
  const piece = ([x, y], slack = 10) => { let best = null, d = 1e9; for (const p of L) { if (!held(p) || p === N.knot) continue; const q = at(p), e = Math.hypot(X(q[0]) - x, Y(q[1]) - y) - p.r * cam.s; if (e < slack && e < d) { d = e; best = p; } } return best; };
  const near = (t, [x, y]) => { const a = up(t), b = at(t.b), ax = X(a[0]), ay = Y(a[1]), dx = X(b[0]) - ax, dy = Y(b[1]) - ay, u = clamp(((x - ax) * dx + (y - ay) * dy) / (dx * dx + dy * dy)); return [Math.hypot(x - ax - dx * u, y - ay - dy * u), u, ((x - ax) * dy - (y - ay) * dx) / Math.hypot(dx, dy)]; };
  const whole = t => !t.rope && held(t.b) && (!t.a || held(t.a)), string = (q, slack) => { let best = null; for (const t of T) { if (!whole(t)) continue; const n = near(t, q); if (n[0] < slack && (!best || n[0] < best[1][0])) best = [t, n]; } return best; };
  /* a hand that crosses a thread plucks it */
  const cross = (a, b) => { for (const t of T) { if (!whole(t)) continue; const p = near(t, a), q = near(t, b); if (p[2] * q[2] < 0 && q[1] > .02 && q[1] < .98) { t.hv += Math.max(-900, Math.min(900, (p[2] - q[2]) * 26)); if (slash && goal === 4) cut(t, q[1]); wake(); } } }; let slash = false;
  const point = q => { const p = q && piece(q), s = q && !p && goal === 4 ? string(q, 14) : null; stage.style.cursor = p === CLAIM && goal < 4 ? 'grab' : p && goal !== 4 && goal > 0 ? 'pointer' : s ? 'pointer' : ''; const o = goal === 1 || goal === 2 || goal === 3 ? p : null; if (o !== over || (s && s[0]) !== overT) { over = o; overT = s ? s[0] : null; wake(); } };
  stage.addEventListener('pointerdown', e => { if (e.button) return; const q = pos(e), p = piece(q, e.pointerType === 'touch' ? 18 : 10); mouse = q; if (p === CLAIM && !mending) { drag = { x: 0, y: 0, from: q, far: 0 }; pulled = 0; stage.setPointerCapture(e.pointerId); stage.style.cursor = 'grabbing'; e.preventDefault(); return wake(); } if (goal === 4) { const s = string(q, e.pointerType === 'touch' ? 22 : 14); if (s) cut(...[s[0], s[1][1]]); else slash = true; return; } if (p) pick(p); });
  stage.addEventListener('pointermove', e => { const q = pos(e); if (drag) { drag.x = q[0] - drag.from[0]; drag.y = q[1] - drag.from[1]; drag.far = Math.max(drag.far, Math.hypot(drag.x, drag.y)); pulled = Math.max(0, drag.y); return wake(); } if (!Flat.moved()) return; if (mouse) cross(mouse, q); mouse = q; if (e.pointerType === 'mouse') point(q); });
  const let_ = () => { slash = false; if (!drag) return; const d = drag; drag = null; stage.style.cursor = ''; if (d.far < 6 && goal) pick(CLAIM); else if (d.far < 6) walk(1); else if (goal < 3 && pulled > 80) walk(goal + 1); pulled = 0; wake(); }; stage.addEventListener('pointerup', let_); stage.addEventListener('pointercancel', let_); stage.addEventListener('pointerleave', () => { mouse = null; point(null); });
  stage.addEventListener('keydown', e => { const d = { ArrowLeft: -1, ArrowUp: -1, ArrowRight: 1, ArrowDown: 1 }[e.key], P = L.filter(p => p.say); if (!d) return; e.preventDefault(); if (goal !== 2) walk(2); pick(P[(P.indexOf(sel) + d + P.length) % P.length]); });
  /* under a finger the claim is pulled, and the rest of the page scrolls */
  stage.addEventListener('touchstart', e => { const t = e.touches[0]; if (piece(pos(t), 18) === CLAIM) e.preventDefault(); }, { passive: false });

  /* ---- words ---- */
  const steps = [...document.querySelectorAll('.hang .step')], walk = k => scrollTo({ top: steps[k].getBoundingClientRect().top + scrollY, behavior: calm.matches ? 'auto' : 'smooth' });
  const find = p => D.all.findIndex(x => Proof.short(x.n) === p.id), lean = i => { const box = $('#lean'); Proof.show(box, D, i, lead); if (D.all[i].k !== 'theorem') { const b = Proof.make('button', 'btn line', 'Back to the theorem'); b.type = 'button'; b.addEventListener('click', () => lean(find(sel))); box.lastChild.prepend(b); } }, lead = i => { const p = N[Proof.short(D.all[i].n)]; p ? pick(p) : lean(i); };
  const words = () => Shell.words($('#tried'), ...sel.say(with_)), read = () => { Shell.words($('#says'), sel.t); words(); if (D) lean(find(sel)); };
  const pick = p => { sel = p; read(); if (goal === 1 || goal === 3) walk(2); wake(); }; let D = null; read(); $('#with').addEventListener('input', e => { with_ = +e.target.value; words(); }); $('#tie').addEventListener('click', tie);
  document.querySelectorAll('.facts li').forEach(e => { const p = N[e.dataset.p]; e.addEventListener('pointerenter', () => { over = p; wake(); }); e.addEventListener('pointerleave', () => { over = null; wake(); }); });
  const scene = () => { const m = innerHeight / 2; let k = 0; steps.forEach((s, i) => { if (s.getBoundingClientRect().top < m) k = i; }); if (k !== goal) { if (goal === 4 && !mending && L.some(p => !held(p))) tie(); goal = k; over = overT = null; wake(); } }; addEventListener('scroll', scene, { passive: true }); scene(); cam.k.x = goal;
  window.hang = { N, T, cam, cut, tie, pick, at, X, Y, get goal() { return goal; }, get mending() { return mending; } };
  const box_ = $('#proof'); try { D = await Proof.load(box_.dataset.tree); D.at = box_.dataset.at; lean(find(sel)); } catch { box_.classList.add('fixed'); }
})();
