/* The eye and the thread. The eye finds by itself where to stand so that the words never touch the machine. The thread writes the titles in the air,
   and beside the thing to be touched it shows the movement of the hand. Lengths in the world are in radii of the record; on the screen, in pixels. */
window.View = (E, calm) => {
  'use strict';
  const { V, ring, K } = E, TAU = Math.PI * 2, clamp = (x, a = 0, b = 1) => Math.max(a, Math.min(b, x)), smooth = (x, a = 0, b = 1) => { x = clamp((x - a) / (b - a)); return x * x * (3 - 2 * x); }, WARM = [1, .84, .60], PALE = [1, .95, .86]; /* the signs are paler than the titles: they lie on gold as well as on blue */
  const v = { W: 1, H: 1, safe: [0, 0, 0, 0], cam: null, goal: null, soft: null, vel: {}, off: { az: 0, el: 0 }, peek: { x: 0, y: 0, tx: 0, ty: 0 }, now: null, plate: null, tilt: [0, 0], heads: null, tray: false };
  const dirOf = (az, el) => [Math.sin(az) * Math.cos(el), -Math.cos(az) * Math.cos(el), Math.sin(el)];
  function pose(c, W = v.W, H = v.H) { const e = V.add([c.tx, c.ty, c.tz], V.mul(dirOf(c.az, c.el), Math.exp(c.d))), f = V.unit(V.sub([c.tx, c.ty, c.tz], e)), r = V.unit(V.cross(f, [0, 0, 1])), u = V.cross(r, f), t = Math.tan(c.fov / 2); return { eye: e, target: [c.tx, c.ty, c.tz], f, r, u, t, asp: W / H, W, H, fov: c.fov, shift: [c.sx, c.sy], focus: Math.exp(c.fd), blur: c.blur }; }
  const place = (q, x, y, z) => { const a = (2 * x / q.W - 1 - q.shift[0]) * z * q.t * q.asp, b = (1 - 2 * y / q.H - q.shift[1]) * z * q.t; return [q.eye[0] + q.f[0] * z + q.r[0] * a + q.u[0] * b, q.eye[1] + q.f[1] * z + q.r[1] * a + q.u[1] * b, q.eye[2] + q.f[2] * z + q.r[2] * a + q.u[2] * b]; };
  const project = (q, p) => { const d = V.sub(p, q.eye), z = V.dot(d, q.f); return [((V.dot(d, q.r) / (z * q.t * q.asp) + q.shift[0]) + 1) / 2 * q.W, (1 - (V.dot(d, q.u) / (z * q.t) + q.shift[1])) / 2 * q.H, z]; };
  const ray = (q, x, y) => V.unit(V.sub(place(q, x, y, 1), q.eye)), onPlane = (q, x, y, n, k) => { const d = ray(q, x, y), s = V.dot(d, n); if (Math.abs(s) < 1e-4) return null; const t = (k - V.dot(q.eye, n)) / s; return t > 0 ? V.add(q.eye, V.mul(d, t)) : null; };

  /* ---- what must be seen, and what the words must not touch ---- */
  const circle = (r, z, n = 28) => Array.from({ length: n }, (_, i) => ring(i / n, r, z)), flower = (a, open) => { const L = []; for (let i = 0; i < 10; i++) { const w = i / 10 * TAU, R = .12 + .40 * open, o = 1.93 + Math.cos(w) * R * .62, z = 1.27 - .12 * (1 - open) + Math.cos(w + 2.2) * R * .8; L.push(V.add(ring(a, o, z), V.mul([Math.cos(a * TAU), -Math.sin(a * TAU), 0], Math.sin(w) * R))); } return L; };
  const DRUM = [...circle(K.BASE, -.80, 48), ...circle(1.95, .06, 40)], HAND = [ring(K.CRANK, 2.55, .24), ring(K.CRANK, 2.55, -.80)];
  const FEET = [0, 1 / 3, 2 / 3].map(a => ring(a, K.FOOT + .05, K.WATER - .30)); /* the points on which it stands, and a little of the water */
  const TRAY = [...Array(13).keys()].flatMap(i => { const a = K.TRAY.c + K.TRAY.h * (i / 6 - 1); return [1.891, 1.60].map(r => V.add(ring(a, r, K.TRAY.z - .02), [0, -K.TRAY.out, 0])); }), tray = () => v.tray ? TRAY : [];
  const sets = { whole: h => [...DRUM, ...HAND, ...FEET, ...h.flatMap(a => flower(a, 1))], machine: h => [...DRUM, ...HAND, ...tray(), ...h.flatMap(a => flower(a, 1))], top: h => [...circle(1.92, .06), ...h.flatMap(a => flower(a, 1))], disc: h => [...circle(1.36, .2), ...h.flatMap(a => [ring(a, 1.7, .9)])], deck: h => [...circle(2.03, .0), ...h.flatMap(a => flower(a, 0))], body: () => [...DRUM, ...HAND] };
  /* what the words may not touch, each thing by itself: for the test */
  const things = (h, open) => [DRUM, HAND, ...v.tray ? [TRAY] : [], ...h.map((a, j) => flower(a, open[j]))];
  const box = (q, L) => { let a = 1e9, b = 1e9, c = -1e9, d = -1e9; for (const p of L) { const s = project(q, p); if (s[2] < .2) return null; a = Math.min(a, s[0]); c = Math.max(c, s[0]); b = Math.min(b, s[1]); d = Math.max(d, s[1]); } return [a, b, c, d]; };
  /* the nearest place from which everything asked for fits beside the words */
  function compose(shot, words, heads) {
    const { W, H } = v, foot = shot.foot || 1, focus = sets[shot.set || 'machine'](heads), all = sets.machine(heads), A = words ? shot.low && !words.tall ? [words.area[0], H * shot.low, words.area[2], words.area[3]] : [...words.area] : [W * .04, H * .06, W * .96, H * .94], c = { tx: shot.t[0], ty: shot.t[1], tz: shot.t[2], az: words && words.tall ? shot.phone ?? shot.az : shot.az, el: shot.el, fov: shot.fov || .40, sx: 0, sy: 0, blur: shot.blur ?? .25, d: 0, fd: 0 }; A[3] = Math.min(A[3], H * foot); /* room for what hangs between the words and the machine */ if (words && words.tall && shot.under) A[1] += W * shot.under; let last = null;
    for (let i = 0; i < 90; i++) { c.d = Math.log(2.4) + i * .024; const q = pose(c, W, H), f = box(q, focus), o = box(q, all); if (!f || !o) continue; let sx = (A[0] + A[2]) / 2 - (f[0] + f[2]) / 2, sy = (A[1] + A[3]) / 2 - (f[1] + f[3]) / 2, fit = f[2] - f[0] <= A[2] - A[0] && f[3] - f[1] <= A[3] - A[1]; if (words) { if (words.side === 'L') { if (o[0] + sx < A[0]) sx = A[0] - o[0]; } else if (words.side === 'R') { if (o[2] + sx > A[2]) sx = A[2] - o[2]; } else if (o[1] + sy < A[1]) sy = A[1] - o[1]; const m = W * .012; fit = fit && f[0] + sx >= (words.side === 'L' ? A[0] - 1 : -m) && f[2] + sx <= (words.side === 'R' ? A[2] + 1 : W + m) && f[3] + sy <= (words.tall ? A[3] + 14 : H + H * .02); } last = { ...c, sx: 2 * sx / W, sy: -2 * sy / H }; if (fit) break; }
    last.fd = Math.log(shot.fd || Math.exp(last.d) * (shot.near || 1)); return last;
  }
  /* where the words go: a column at a side, or on top when the window is narrow */
  const RTL = /[\u0590-\u08ff\ufb1d-\ufefc]/;
  function column(title, side, measure) {
    const { W, H, safe: [sT, sR, sB, sL] } = v, tall = W < 760 && W / H < 1.2 || W / H < .95, pad = clamp(W * .042, 20, 72), cap = tall ? clamp(W * .064, 24, 40) : clamp(Math.min(W * .0302, H * .058), 27, 62), wide = tall ? W - 2 * pad : clamp(cap * 10.25, 270, W * .315), lines = title ? Letters.wrap(title, wide / cap) : [], lh = cap * 1.52, tw = Math.max(0, ...lines.map(s => Letters.set(s).w * cap)), text = measure(wide, tall), top = tall ? 74 + sT : clamp((H - lines.length * lh - text) * .45, H < 480 ? 58 : 84, 1e9), x = side === 'R' && !tall ? W - pad - sR - wide : pad + sL, y = top + lines.length * lh + (lines.length ? cap * .30 : 0), gap = tall ? 14 : clamp(W * .028, 24, 48), edge = Math.max(tw, wide) + gap;
    return { side: tall ? 'T' : side, tall, x, top, y, cap, lh, lines, wide, foot: y + text, rtl: RTL.test(title), pivot: [x + wide / 2, (top + y + text) / 2], area: tall ? [8, y + text + gap, W - 8, H - 72 - sB] : side === 'R' ? [pad * .6 + sL, H < 480 ? 26 : 66, W - pad - sR - wide - gap, H - 34] : [pad + sL + edge, H < 480 ? 26 : 66, W - pad * .5 - sR, H - 34] };
  }

  /* ---- the thread ---- */
  const poly = (P, col, k, w, px, over, a = 0, b = 1e9, s0 = 0) => { let s = s0; for (let i = 1; i < P.length; i++) { const p = P[i - 1], q = P[i], l = Math.hypot(q[0] - p[0], q[1] - p[1], q[2] - p[2]), e = s + l; if (e > a && s < b && l > 0) { const u = Math.max(0, (a - s) / l), w1 = Math.min(1, (b - s) / l), m = (x, y, z) => x + (y - x) * z; E.seg(m(p[0], q[0], u), m(p[1], q[1], u), m(p[2], q[2], u), m(p[0], q[0], w1), m(p[1], q[1], w1), m(p[2], q[2], w1), s + l * u, s + l * w1, col[0], col[1], col[2], k, w, px, over); } s = e; } return s; };
  const len = P => { let s = 0; for (let i = 1; i < P.length; i++) s += Math.hypot(P[i][0] - P[i - 1][0], P[i][1] - P[i - 1][1], P[i][2] - P[i - 1][2]); return s; };
  const spots = []; const live = []; let head = null;
  /* The title and the lines under it stand on one plate before the eye. When the visitor walks round the machine the whole plate leans a little with him, as one thing, and comes back with him.
     The page puts the lines under the title with the same numbers (story.js, lay), so the two never part. x, y: where on the screen, when the plate stands straight */
  function onPlate(q, w, z0, x, y) {
    const f = q.H / (2 * q.t), [a, b] = v.tilt, X = x - w.pivot[0], Y = y - w.pivot[1], x1 = X * Math.cos(a), z1 = -X * Math.sin(a), y2 = Y * Math.cos(b) - z1 * Math.sin(b), z2 = Y * Math.sin(b) + z1 * Math.cos(b), z = z0 * (1 - z2 / f), l = (w.pivot[0] + x1 - (1 + q.shift[0]) * q.W / 2) * z0 / f, u = ((1 - q.shift[1]) * q.H / 2 - w.pivot[1] - y2) * z0 / f;
    return [q.eye[0] + q.f[0] * z + q.r[0] * l + q.u[0] * u, q.eye[1] + q.f[1] * z + q.r[1] * l + q.u[1] * u, q.eye[2] + q.f[2] * z + q.r[2] * l + q.u[2] * u];
  }
  function write(words, goal) {
    const q = pose(goal), z = Math.exp(goal.d) * .62, u = 2 * z * q.t / v.H, L = []; let s = 0;
    words.lines.forEach((line, i) => { const base = words.top + i * words.lh + words.cap * 1.08, g = Letters.set(line), x0 = words.rtl ? words.x + words.wide - g.w * words.cap : words.x; for (const P of g.L) { const W3 = P.map(p => [x0 + p[0] * words.cap, base - p[1] * words.cap]), l = len2(W3) * u; L.push({ P: W3, s, l }); s += l + .15 * words.cap * u; } });
    const T = { L, words, z, total: s, w: calm.matches ? s : 0, e: 0, going: false, wait: .55, thick: words.cap * .070 * u, unit: u, lead: null, li: 0, lo: 0, anchor: place(q, words.x, words.y, z), at: [words.x, words.y], speed: s / clamp(.55 + words.lines.join('').length * .026, .8, 1.5) }; live.push(T); head = T; return T;
  }
  const len2 = P => { let s = 0; for (let i = 1; i < P.length; i++) s += Math.hypot(P[i][0] - P[i - 1][0], P[i][1] - P[i - 1][1]); return s; };
  /* a title that goes stays where it was in the world while the eye leaves */
  const freeze = T => { if (T.going) return; T.going = true; if (T.lead) T.lead = { ...T.lead, done: true }; const q = v.now || pose(v.goal); for (const o of T.L) o.P = o.P.map(p => onPlate(q, T.words, T.z, ...p)); };
  /* what the hand can do here, shown on the thing itself: a ring round what can be touched, or a light that goes the way of the hand, again and again. Always in front, with a dark edge, so that nothing behind it hides it */
  function lead(T, how) { if (!T) return; T.lead = how || null; T.li = calm.matches ? 1 : 0; T.lo = 0; T.t = 0; }
  /* a title waits until the eye is almost where it can be read */
  const arrived = T => { if (!v.now) return true; const p = project(v.now, T.anchor); return Math.hypot(p[0] - T.at[0], p[1] - T.at[1]) < v.W * .035; };
  const mark = (P, k, w, px, a, b, col = PALE) => { if (k < .01) return; let s = 0; for (let i = 1; i < P.length; i++) { const l = Math.hypot(P[i][0] - P[i - 1][0], P[i][1] - P[i - 1][1], P[i][2] - P[i - 1][2]); if (a === undefined || s + l > a && s < b) E.dark(P[i - 1], P[i], Math.min(.9, k), w * 4.2, px * 4.4); s += l; } poly(P, col, k, w, px, 2, a, b); };
  function sign(T, dt, t) {
    const h = T.lead; T.t += dt; T.li = Math.min(1, T.li + dt / .5); if (h.done) T.lo = Math.min(1, T.lo + dt / .3); T.hush = (T.hush || 0) + ((h.hide && h.hide() ? 1 : 0) - (T.hush || 0)) * (1 - Math.exp(-8 * dt)); const k = smooth(T.li) * (1 - T.lo) * (1 - T.hush); if (k < .01) return; const P = h.path(t);
    if (h.kind === 'ring') { mark(P, k * (.95 + .35 * Math.sin(t * 3.4)), .0065, 1.8); return; }
    /* several things of the same kind: each has its ring, and a wave of light goes round them all */
    if (h.kind === 'rings') { P.forEach((c, i) => { const w = Math.pow(.5 + .5 * Math.cos(t * 2.4 - i / P.length * TAU), 3); mark(c, k * (.42 + .95 * w), .0060, 1.6); }); return; }
    const n = len(P), f = (t * (h.pace || .55)) % 1.5, c = Math.min(1, smooth(f)) * n, fade = 1 - smooth(f, 1.05, 1.4); for (let j = 1; j < P.length; j++) E.dark(P[j - 1], P[j], .92 * k, .040, 12); mark(P, k * 1.5, .0062, 1.8); /* a comet goes along the way of the hand */
    for (let j = 0; j < 5; j++) poly(P, PALE, k * fade * (.9 + j * .6), .0070 + .0026 * j, 1.8 + j * .4, 2, Math.max(0, c - n * .30 * (1 - j / 5)), c);
    let r = c; for (let j = 1; j < P.length; j++) { const d = len([P[j - 1], P[j]]); if (r <= d + 1e-6) { const p = V.mix(P[j - 1], P[j], d ? r / d : 0); E.dark(p, [p[0] + .002, p[1], p[2]], .95 * k * fade, .105, 22); E.seg(...p, p[0] + 1e-4, p[1], p[2], 0, 0, 1, .95, .86, 3.8 * k * fade, .046, 9, 2); break; } r -= d; }
  }
  function update(dt, t, writing) {
    let busy = 0;
    for (let i = live.length; i--;) {
      const T = live[i], at_ = T.going ? null : p => onPlate(v.now, T.words, T.z, ...p); if (T.going) { T.e += dt * T.total / .42; T.lo = Math.min(1, T.lo + dt / .35); if (T.e >= T.total || calm.matches) { live.splice(i, 1); if (head === T) head = null; continue; } }
      else if ((T.wait -= dt) <= 0 && (T.w > 0 || arrived(T) || T.wait < -2.5) && T.w < T.total) { T.w = Math.min(T.total, T.w + dt * T.speed); busy = 1; }
      const k = 2.7; for (const { P, s, l } of T.L) { if (s > T.w || s + l < T.e) continue; poly(at_ ? P.map(at_) : P, WARM, k, T.thick, 1.35, 2, T.e - s, T.w - s); }
      if (T.w > 0 && T.w < T.total && !T.going) for (const { P: P2, s, l } of T.L) if (s <= T.w && s + l > T.w) { const P = P2.map(at_); let r = T.w - s; for (let j = 1; j < P.length; j++) { const d = len([P[j - 1], P[j]]); if (r <= d) { const p = V.mix(P[j - 1], P[j], r / d); E.seg(...p, p[0] + 1e-4, p[1], p[2], 0, 0, 1, .9, .74, 5, T.thick * 2.1, 3, 2); break; } r -= d; } }
      if (T.lead && (T.w >= T.total * .98 || T.going)) sign(T, dt, t);
    }
    return busy;
  }
  /* a triangle, and the threads that fill it like a stretched net when its corners agree */
  function net(A, B, C, col, k, f, over = 0, w = .0055) { for (const [p, q] of [[A, B], [B, C], [C, A]]) E.seg(...p, ...q, 0, 1, ...col, k, w, 1.5, over); if (f > .01) { const n = 15, m = Math.max(1, Math.round(n * f)); for (const [a, b, c] of [[A, B, C], [B, C, A], [C, A, B]]) for (let i = 1; i <= m; i++) { const u = i / (n + 1), p = V.mix(a, b, u), q = V.mix(b, c, u); E.seg(...p, ...q, 0, 1, ...col, k * .42, w * .42, .8, over); } } }

  /* ---- each frame ---- */
  const KEYS = ['tx', 'ty', 'tz', 'az', 'el', 'd', 'fov', 'sx', 'sy', 'blur', 'fd'];
  function step(dt, t, free) {
    const g = v.goal; if (!v.cam || calm.matches && v.jump) { v.cam = { ...g }; v.soft = { ...g }; for (const k of KEYS) v.vel[k] = 0; v.jump = false; }
    /* the aim moves first and the eye goes after it: a soft start, a soft landing, and it can change its mind halfway */
    const w0 = v.pace || 1; for (const k of KEYS) { v.soft[k] += (g[k] - v.soft[k]) * (1 - Math.exp(-dt * 3.1 * w0)); const w = (k === 'fd' || k === 'blur' ? 4.2 : 3.0) * w0, x = v.cam[k] - v.soft[k], e = Math.exp(-w * dt), s = v.vel[k] + w * x; v.cam[k] = v.soft[k] + (x + s * dt) * e; v.vel[k] = (v.vel[k] - w * s * dt) * e; }
    if (!free) { v.off.az *= Math.exp(-1.6 * dt); v.off.el *= Math.exp(-1.6 * dt); } const m = calm.matches ? 0 : 1; v.peek.x += (v.peek.tx - v.peek.x) * (1 - Math.exp(-2.4 * dt)); v.peek.y += (v.peek.ty - v.peek.y) * (1 - Math.exp(-2.4 * dt));
    const c = { ...v.cam }; c.az += v.off.az + m * (.010 * Math.sin(t * .23) + .030 * v.peek.x); c.el = clamp(c.el + v.off.el + m * (.006 * Math.sin(t * .19) + .018 * v.peek.y), .06, 1.42); v.tilt = [clamp(-v.off.az * .30, -.225, .225), clamp(v.off.el * .30, -.10, .10)]; let q = pose(c);
    /* walking round it, the machine makes room by itself: it never comes under the words */
    const w = v.plate, a = Math.hypot(v.off.az, v.off.el); if (w && v.heads && a > 1e-4) { const o = box(q, sets.machine(v.heads)), k = smooth(a, 0, .05), A = w.area; if (o) { if (w.side === 'L') c.sx += 2 * Math.max(0, A[0] - o[0]) / v.W * k; else if (w.side === 'R') c.sx -= 2 * Math.max(0, o[2] - A[2]) / v.W * k; else c.sy -= 2 * Math.max(0, A[1] - o[1]) / v.H * k; q = pose(c); } }
    return v.now = q;
  }
  const far = () => { let s = 0; for (const k of ['az', 'el', 'd', 'sx', 'sy', 'tx', 'ty']) s += Math.abs(v.cam[k] - v.goal[k]); return s; };
  Object.defineProperty(v, 'head', { get: () => head && !head.going ? head : null });
  return Object.assign(v, { pose, place, project, ray, onPlane, compose, things, column, write, lead, update, net, poly, len, mark, step, far, live, onPlate, clear: () => { live.forEach(freeze); }, clamp, smooth, WARM, spots });
};
