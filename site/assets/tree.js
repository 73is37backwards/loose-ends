/* A proof as a mobile that has no end: every theorem hangs from the ones that it uses, and each of those is a mobile of its own, smaller. To go up to a piece is to come
   nearer to it. The picture of a piece is always the same, wherever it hangs, so nothing is ever rearranged: only the eye moves. */
(function (root) {
  'use strict';
  const STEP = .46, R = .092, WIDE = .5, BAR = -1.08, NAIL = -1.22, { clamp } = Flat;
  /* how large a piece is drawn, for a mobile s wide. One that is far is drawn a little larger, to be seen and pressed; it still touches no other */
  const ray = s => Math.max(R * s, Math.min(3.5, .16 * s));

  const AXIOM_DESC = { propext: 'Propositional extensionality', 'Classical.choice': 'Axiom of choice', 'Quot.sound': 'Quotient soundness' };
  const axDesc = a => AXIOM_DESC[a] || 'Audited Lean axiom';

  /* Refined flat architectural tooltip with pointer notch, crisp border, optional subtitle, clamped inside canvas bounds */
  function tag(g, text, x, y, W, H, off = 14, sub = '') {
    if (!text) return;
    g.save();
    const dark = Shell.isDark(), padX = 12, padY = sub ? 8 : 7, maxW = Math.max(80, W - 24);
    const mono = '600 12px ui-monospace, SFMono-Regular, Menlo, Consolas, monospace';
    const sans = '500 11px Schibsted, sans-serif';
    const fit = (str, font) => {
      g.font = font;
      let s = str;
      if (g.measureText(s).width + padX * 2 > maxW) {
        while (s.length > 4 && g.measureText(s + '…').width + padX * 2 > maxW) s = s.slice(0, -1);
        s += '…';
      }
      return [s, g.measureText(s).width];
    };
    const [s1, w1] = fit(text, mono);
    const [s2, w2] = sub ? fit(sub, sans) : ['', 0];
    const w = Math.ceil(Math.max(w1, w2) + padX * 2);
    const h = sub ? 42 : 28, notch = 6;
    const bx = Math.max(12, Math.min(W - w - 12, Math.round(x - w / 2)));
    const above = y - off - notch - h >= 8;
    const by = above ? Math.round(y - off - notch - h) : Math.min(H - h - 8, Math.round(y + off + notch));
    const nx = Math.max(bx + 10, Math.min(bx + w - 10, Math.round(x)));

    g.fillStyle = Flat.P.paper;
    g.strokeStyle = dark ? 'rgba(241,239,233,0.22)' : 'rgba(27,29,33,0.22)';
    g.lineWidth = 1;
    g.shadowColor = dark ? 'rgba(0,0,0,0.42)' : 'rgba(0,0,0,0.14)';
    g.shadowBlur = 14;
    g.shadowOffsetY = above ? 5 : -3;
    g.beginPath();
    if (above) {
      g.moveTo(bx, by); g.lineTo(bx + w, by); g.lineTo(bx + w, by + h);
      g.lineTo(nx + notch, by + h); g.lineTo(nx, by + h + notch); g.lineTo(nx - notch, by + h);
      g.lineTo(bx, by + h);
    } else {
      g.moveTo(bx, by); g.lineTo(nx - notch, by); g.lineTo(nx, by - notch); g.lineTo(nx + notch, by);
      g.lineTo(bx + w, by); g.lineTo(bx + w, by + h); g.lineTo(bx, by + h);
    }
    g.closePath();
    g.fill();
    g.shadowColor = 'transparent'; g.shadowBlur = 0; g.shadowOffsetY = 0;
    g.stroke();

    g.textAlign = 'left'; g.textBaseline = 'middle';
    g.font = mono; g.fillStyle = Flat.P.ink;
    g.fillText(s1, bx + padX, sub ? by + padY + 6 : by + h / 2 + .5);
    if (sub) {
      g.font = sans; g.fillStyle = Flat.P.soft;
      g.fillText(s2, bx + padX, by + padY + 21);
    }
    g.restore();
  }

  /* ---- the geometry of a piece, in its own measure: it hangs at 0, 0 and its mobile is one wide ---- */
  class Mobile {
    constructor(uses, top) { this.uses = uses; this.top = top; this.memo = new Map(); this.big = new Map(); }
    /* how many pieces there are above, counted as they are drawn */
    size(i) { let n = this.big.get(i); if (n === undefined) { this.big.set(i, 1); n = 1; for (const c of this.uses(i)) n = Math.min(1e9, n + this.size(c)); this.big.set(i, n); } return n; }
    of(i) {
      let m = this.memo.get(i); if (m) return m; const U = this.uses(i), k = U.map(c => 3 + Math.log2(this.size(c))), sum = k.reduce((a, b) => a + b, 0), w = k.map(x => Math.min(WIDE, .92 * x / sum)), gap = (.92 - w.reduce((a, b) => a + b, 0)) / U.length; let at = -.46; m = { kids: [], high: R, half: R }; this.memo.set(i, m);
      U.forEach((c, n) => { const x = at + (gap + w[n]) / 2, y = -STEP * (1 - .72 * x * x), s = this.of(c); at += gap + w[n]; m.kids.push({ i: c, x, y, w: w[n] }); m.high = Math.max(m.high, -y + w[n] * s.high); m.half = Math.max(m.half, Math.abs(x) + w[n] * s.half); }); return m;
    }
    /* the piece at the end of a way: the numbers of the threads that one follows from the result */
    at(way) { return way.reduce((i, n) => this.uses(i)[n], this.top); }
    /* the shortest way to every piece */
    ways() { if (!this.all) { this.all = new Map([[this.top, []]]); for (const [i, w] of this.all) this.uses(i).forEach((c, n) => { if (!this.all.has(c)) this.all.set(c, [...w, n]); }); } return this.all; }
    /* a view, x, y and the width of a point, as it is seen from the piece n steps before the end of the way */
    lift(v, way, to) { let { x, y, k } = v; for (let n = way.length - 1; n >= to; n--) { const c = this.of(this.at(way.slice(0, n))).kids[way[n]]; x = c.x + c.w * x; y = c.y + c.w * y; k *= c.w; } return { x, y, k }; }
  }
  const same = (a, b) => { let n = 0; while (n < a.length && n < b.length && a[n] === b[n]) n++; return n; };
  /* the way between two views that seems shortest to the eye: it goes back a little to see where it goes (van Wijk and Nuij, 2003) */
  function travel(a, b, wide) {
    const wa = a.k * wide, wb = b.k * wide, dx = b.x - a.x, dy = b.y - a.y, d2 = dx * dx + dy * dy, d = Math.sqrt(d2), r = 1.35;
    if (d < 1e-6 * wa) { const S = Math.log(wb / wa) / r; return { S: Math.abs(S), at: u => ({ x: a.x + dx * u, y: a.y + dy * u, k: a.k * Math.exp(r * u * S) }) }; }
    const f = (w, s) => { const b0 = (wb * wb - wa * wa + s * r ** 4 * d2) / (2 * w * r * r * d); return Math.log(Math.sqrt(b0 * b0 + 1) - b0); }, r0 = f(wa, 1), r1 = f(wb, -1), S = (r1 - r0) / r;
    return { S, at: u => { const s = u * S, c0 = Math.cosh(r0), q = wa / (r * r * d) * (c0 * Math.tanh(r * s + r0) - Math.sinh(r0)); return { x: a.x + q * dx, y: a.y + q * dy, k: a.k * c0 / Math.cosh(r * s + r0) }; } };
  }

  /* Up/down follow the dependency path; left/right stay among siblings. A boundary is not a request for global Back/Next. */
  function keyWay(e, m, w, pick) {
    if (!['ArrowUp', 'ArrowDown', 'ArrowLeft', 'ArrowRight', 'Home'].includes(e.key) || e.metaKey || e.altKey || e.ctrlKey || e.shiftKey) return;
    e.preventDefault();
    const parent = w.slice(0, -1), n = w.at(-1), step = e.key === 'ArrowLeft' ? -1 : 1;
    const to = e.key === 'Home' ? [] : e.key === 'ArrowUp' ? (m.uses(m.at(w)).length ? [...w, 0] : null) : e.key === 'ArrowDown' ? (w.length ? parent : null) : w.length && n + step >= 0 && n + step < m.uses(m.at(parent)).length ? [...parent, n + step] : null;
    if (to && to.join() !== w.join()) pick(to);
  }

  /* ---- the stage ---- */
  /* A thread between two pieces is one curve, at rest, under the pointer and while it swings: h, how far its middle has gone to one side, moves the whole curve and never makes another of it */
  const strand = (x, y, X, Y, h = 0) => { const dx = X - x, dy = Y - y, l = Math.hypot(dx, dy) || 1, a = -dy / l * h * 4 / 3, b = dx / l * h * 4 / 3; return [x, y, x + dx * .32 + a, y + dy * .42 + b, X - dx * .22 + a, Y - dy * .42 + b, X, Y]; };
  const hang = (g, c) => { g.moveTo(c[0], c[1]); g.bezierCurveTo(c[2], c[3], c[4], c[5], c[6], c[7]); };
  const along = (c, u) => { const v = 1 - u, p = v * v * v, q = 3 * v * v * u, r = 3 * v * u * u, s = u * u * u; return [p * c[0] + q * c[2] + r * c[4] + s * c[6], p * c[1] + q * c[3] + r * c[5] + s * c[7]]; };
  /* for the hand. far: how far a place is from the curve; meets: where along the curve a straight step from a to b goes across it, or -1. A thread can be many windows long, so both look closer where it matters */
  const BITS = 24, far = (c, x, y) => { const d = u => { const p = along(c, clamp(u)); return Math.hypot(p[0] - x, p[1] - y); }; let u = 0; for (let k = 1; k <= BITS; k++) if (d(k / BITS) < d(u)) u = k / BITS; for (let w = .5 / BITS; w > 1e-6; w /= 2) for (const v of [u - w, u + w]) if (d(v) < d(u)) u = v; return d(u); };
  const meets = (c, a, b) => {
    const dx = b[0] - a[0], dy = b[1] - a[1], l = dx * dx + dy * dy, side = u => { const p = along(c, u); return (p[0] - a[0]) * dy - (p[1] - a[1]) * dx; };
    for (let k = 0; l && k < BITS; k++) { let u = k / BITS, v = (k + 1) / BITS; const s = side(u); if (s * side(v) >= 0) continue; for (let n = 0; n < 24; n++) { const m = (u + v) / 2; if (side(m) * s > 0) u = m; else v = m; } const p = along(c, u), q = ((p[0] - a[0]) * dx + (p[1] - a[1]) * dy) / l; if (q >= 0 && q < 1) return u; }
    return -1;
  };
  class Tree {
    /* o: uses(i), top, colour(i), name(i), loose, axioms(), rootAxioms(), pick(way), point(i, word) */
    constructor(el, o) {
      this.o = o; this.el = el; this.m = new Mobile(o.uses, o.top); this.way = []; this.cam = null; this.trip = null; this.seen = []; this.lines = []; this.sway = { x: 0, v: 0 }; this.hum = new Map(); this.drag = null; this.rub = { x: 0, v: 0 }; this.rubx = { x: 0, v: 0 }; this.lit = null; this.litAt = null; this.told = null; this.glow = { x: 0, v: 0 }; this.sel = null; this.mouse = null; this.word = ''; this.tip = null; this.beam = null; this.pins = [];
      this.flat = new Flat(el, (g, w, h, t, dt) => this.draw(g, w, h, dt), () => { if (!this.trip) this.cam = this.view(); }); this.hands();
    }
    wake() { this.flat.wake(); }
    /* where the eye stands for a piece */
    view(way = this.way) {
      const W = this.flat.w, H = this.flat.h, m = this.m.of(this.m.at(way)), root = !way.length, up = root ? -NAIL + .05 : m.high, low = root && this.o.loose ? .24 : R, tall = up + low, k = Math.max(tall / (H * .84), 2 * Math.max(m.half, root ? .5 : .3) / (W * .88)); return { x: 0, y: (low - up) / 2, k };
    }
    go(way) {
      /* untested: the canvas may not have its size yet */
      if (!this.flat.w) { this.way = this.next = way; this.trip = null; return; } const n = same(this.way, way), a = this.m.lift(this.cam, this.way, n), b = this.m.lift(this.view(way), way, n);
      this.base = way.slice(0, n); this.next = way; this.way = this.base; this.cam = a; const tr = travel(a, b, this.flat.w); this.trip = { ...tr, u: 0, T: clamp((tr.S - .2) / 6) * .7 + .55 }; if (Shell.calm.matches) this.land(); this.end = way; this.wake();
    }
    land() { if (!this.trip) return; this.way = this.next; this.trip = null; this.cam = this.view(); }
    get goal() { return this.trip ? this.next : this.way; }

    move(dt) {
      let busy = false; const was = this.cam;
      if (this.trip) { const t = this.trip; t.u += dt / t.T; if (t.u >= 1) this.land(); else { const u = t.u * t.u * t.u * (t.u * (t.u * 6 - 15) + 10); this.cam = t.at(u); if (dt) this.sway.push = clamp(Math.abs(this.cam.x - was.x) / this.cam.k / dt / 1600) * Math.sign(this.cam.x - was.x) * 26; } busy = true; } else this.sway.push = 0;
      const S = this.sway; if (Shell.calm.matches) S.x = S.v = 0; else if (dt) { S.v += (((S.push || 0) - S.x) * 60 - S.v * 4.2) * dt; S.x += S.v * dt; if (Math.abs(S.x) + Math.abs(S.v) * .1 > .12 || S.push) busy = true; else S.x = S.v = 0; }
      const soft = v => v / (1 + Math.abs(v) / 170), D = this.drag; if (Flat.spring(this.rub, D ? soft(D.y) : 0, dt, D ? 420 : 130, D ? 34 : 13)) busy = true; if (Flat.spring(this.rubx, D ? soft(D.x) : 0, dt, D ? 420 : 130, D ? 34 : 13)) busy = true;
      if (this.lit !== null) this.told = this.lit; if (Flat.glide(this.glow, this.lit === null ? 0 : 1, dt, 18)) busy = true;
      for (const [k, h] of this.hum) { h.v += (-h.x * 2600 - h.v * 5.5) * dt; h.x += h.v * dt; if (Math.abs(h.x) > .1 || Math.abs(h.v) > 2) busy = true; else this.hum.delete(k); } return busy;
    }

    draw(g, W, H, dt) {
      if (!this.cam) this.cam = this.view(); const busy = this.move(dt), P = Flat.P, M = this.m, c = this.cam, seen = this.seen = [], lines = this.lines = [], ends = this.ends = [];
      const soil = getComputedStyle(this.el.parentElement).backgroundColor;
      let up = 0;
      /* the picture begins a few pieces below the one that is looked at: they are near, or cross the window on the way */
      let way = this.way, v = c; while (way.length && up < 14) { v = M.lift(v, way, way.length - 1); way = way.slice(0, -1); up++; }
      const s = 1 / v.k, first = { i: M.at(way), x: W / 2 - v.x * s, y: H / 2 - v.y * s, s, way, up: null, n: 0 }; let q = { ...first }; for (let n = way.length - 1; n >= 0; n--) { const k = M.of(M.at(way.slice(0, n))).kids[way[n]], z = q.s / k.w; q = { x: q.x - k.x * z, y: q.y - k.y * z, s: z }; }
      const bar = q.y + BAR * q.s, nail = q.y + NAIL * q.s, dx = this.rubx.x, dy = this.rub.x, sway = this.sway.x, shift = f => { /* the lowest pieces follow the hand most */ const u = clamp((f.y - bar) / Math.max(1, H - bar)); f.X = f.x + dx * u + sway * u; f.Y = f.y + dy * u; return f; };
      const wide = s => Math.max(.7, Math.min(2, s / 190)), todo = [shift(first)], T = [[], [], []], told = this.glow.x > .01 ? this.told : null, kin = [];
      const next = new Set([this.way.join(), this.goal.join()]);
      while (todo.length) {
        const f = todo.pop(); if (f.x + f.s / 2 < -30 || f.x - f.s / 2 > W + 30 || f.y + ray(f.s) < -20) continue; const m = M.of(f.i); /* what hangs next to where one is, or goes, is always seen, however small */ f.next = !!f.up && next.has(this.key(f.up)); f.r = f.next ? Math.max(ray(f.s), Math.min(1.6, .35 * f.s)) : ray(f.s); if (f.r > 1 || f.next) seen.push(f);
        if (!m.kids.length || f.s < 7) { /* the end of a thread is tied to the bar, wherever a hand takes its piece */ const x = Math.max(q.x - .485 * q.s, Math.min(q.x + .485 * q.s, f.x)), top = Math.max(bar, -10), u = clamp((f.Y - top) / Math.max(1, f.Y - bar)); if (top === bar) ends.push(f.X + (x - f.X) * u); T[f.s < 40 ? 0 : f.s < 200 ? 1 : 2].push([f.X, f.Y, f.X + (x - f.X) * u, top, wide(f.s), 0, true]); continue; }
        m.kids.forEach((k, n) => { const e = shift({ i: k.i, x: f.x + k.x * f.s, y: f.y + k.y * f.s, s: f.s * k.w, up: f, n }); todo.push(e); if (Math.max(f.X, e.X) > -30 && Math.min(f.X, e.X) < W + 30 && e.Y < H + 30) { const l = { a: e, b: f }; if (e.s > 60) lines.push(l); if (told !== null && (e.i === told || f.i === told)) kin.push([f.X, f.Y, e.X, e.Y, this.hum.get(this.key(e))?.x]); const h = this.hum.get(this.key(e)); T[e.s < 40 ? 0 : e.s < 200 ? 1 : 2].push([f.X, f.Y, e.X, e.Y, wide(e.s), h ? h.x : 0, false]); } });
      }
      g.strokeStyle = P.ink; g.lineCap = 'butt';
      for (const [n, L] of T.entries()) {
        if (!L.length) continue;
        g.globalAlpha = ([.24, .52, .85][n]) * (told !== null ? 1 - .38 * this.glow.x : 1);
        g.lineWidth = L.reduce((a, l) => a + l[4], 0) / L.length;
        g.beginPath();
        for (const [x, y, X, Y, , h, straight] of L) {
          if (straight) { g.moveTo(x, y); g.lineTo(X, Y); } else hang(g, strand(x, y, X, Y, h));
        }
        g.stroke();
      }
      g.globalAlpha = 1;
      /* what is pointed at shows what it holds and what holds it. The same theorem can hang in several places: a loose dotted thread goes from one to the next */
      if (told !== null) {
        g.globalAlpha = this.glow.x; g.strokeStyle = P.ink; g.lineWidth = 2.2; g.beginPath();
        for (const l of kin) hang(g, strand(...l));
        g.stroke();
        const L = seen.filter(f => f.i === told && f.X > -10 && f.X < W + 10).sort((a, b) => a.X - b.X);
        if (L.length > 1) { g.strokeStyle = P[this.o.colour(told)]; g.lineWidth = 2.4; g.lineCap = 'round'; g.setLineDash([.1, 7]); g.beginPath(); L.forEach((f, n) => { if (!n) return; const a = L[n - 1], l = Math.hypot(f.X - a.X, f.Y - a.Y); g.moveTo(a.X, a.Y); g.quadraticCurveTo((a.X + f.X) / 2, Math.max(a.Y, f.Y) + Math.min(84, 12 + l * .28), f.X, f.Y); }); g.stroke(); g.setLineDash([]); g.lineCap = 'butt'; }
        g.globalAlpha = 1;
      }
      /* The reference bar, with crisp individual stems for each audited axiom (highlighted cleanly on hover). */
      const ax = this.o.axioms() ?? (this.o.rootAxioms ? this.o.rootAxioms() : null) ?? [];
      this.beam = null; this.pins = [];
      if (bar > -10) {
        this.beam = [q.x, .49 * q.s, bar, nail];
        const a = q.x - .49 * q.s, b = q.x + .49 * q.s, t = Math.max(3, Math.min(6, .007 * q.s));
        const activeAx = this.tip && this.tip.ax >= 0 ? this.tip.ax : -1;
        g.fillStyle = P.ink; g.fillRect(a, bar - t / 2, b - a, t);
        for (const [i, name] of ax.entries()) {
          const X = q.x + .62 * (ax.length === 1 ? 0 : i / (ax.length - 1) - .5) * q.s;
          const on = i === activeAx, pr = Math.max(3.5, Math.min(6, .007 * q.s)) * (on ? 1.25 : 1);
          this.pins.push({ i, name, x: X, bar, nail, r: pr });
          g.globalAlpha = activeAx >= 0 && !on ? .35 : 1;
          Flat.line(g, [X, bar], [X, nail], on ? 2.4 : 1.8, P.ink);
          Flat.dot(g, [X, nail], pr, P.ink);
          if (on) { g.strokeStyle = P.ink; g.lineWidth = 1.6; g.beginPath(); g.arc(X, nail, pr + 4.5, 0, Flat.TAU); g.stroke(); }
        }
        g.globalAlpha = 1;
      }
      /* what is not settled hangs loose from the result */
      if (this.o.loose && !way.length) { const { X: x, Y: y, s } = first, l = Math.min(.12 * s, 90, Math.max(20, H - y - R * s - 14)), e = [x + l * .16 - sway * .5, y + R * s + l]; g.strokeStyle = P.red; g.lineWidth = 2.6; g.lineCap = 'round'; g.beginPath(); g.moveTo(x, y); g.bezierCurveTo(x, y + R * s + l * .3, x - l * .4 - sway * .3, y + R * s + l * .5, e[0], e[1]); g.stroke(); Flat.dot(g, e, 4.5, P.red); }
      for (const f of seen) {
        if (f.Y - f.r >= H + 10) continue;
        if (f.r >= 2.2) Flat.dot(g, [f.X, f.Y], f.r + 2.2, soil);
        Flat.dot(g, [f.X, f.Y], f.r, P[this.o.colour(f.i)]);
      }
      const mark = this.sel, lit = this.lit;
      let litPos = null;
      for (const f of seen) {
        const me = mark && f.i === M.at(mark) && f.s < 900 && mark.length > this.goal.length;
        const on = lit !== null && f.i === lit && ray(f.s) > 1.6;
        if (on && (!litPos || f.r > litPos[2])) litPos = [f.X, f.Y, f.r];
        if (me || on) {
          g.strokeStyle = P.ink; g.lineWidth = me && !on ? 2.4 : 2;
          g.beginPath(); g.arc(f.X, f.Y, ray(f.s) + 5.5, 0, Flat.TAU); g.stroke();
        }
      }
      if (lit !== null && this.o.name) {
        const p = this.litAt || litPos;
        if (p) tag(g, this.o.name(lit), p[0], p[1], W, H, (p[2] || 6) + 10);
      } else if (this.tip) {
        tag(g, this.tip.title, this.tip.x, this.tip.y, W, H, this.tip.off, this.tip.sub);
      }
      return busy;
    }
    key(f) { const L = []; let e = f; while (e.up) { L.push(e.n); e = e.up; } return [...(e.way || []), ...L.reverse()].join(); }
    wayTo(f) { const k = this.key(f); return k ? k.split(',').map(Number) : []; }

    hands() {
      const { el, o } = this, pos = e => { const r = el.getBoundingClientRect(); return [e.clientX - r.left, e.clientY - r.top]; };
      const piece = ([x, y], slack = 12) => { let best = null, d = 1e9; for (const f of this.seen) { const e = Math.hypot(f.X - x, f.Y - y) - f.r; if ((f.r > 1.2 || f.next) && e < slack && e < d) { d = e; best = f; } } return best; };
      /* the thread that goes out of the window leads down to what hangs from here */
      const down = ([x, y], slack = 10) => { const k = this.way.join(), l = k && this.lines.find(l => this.key(l.a) === k); if (!l) return null; return far(strand(l.b.X, l.b.Y, l.a.X, l.a.Y), x, y) < slack ? l.b : null; };
      const findTip = ([x, y]) => {
        const B = this.beam; if (!B) return null;
        let best = null, d = 24;
        for (const p of this.pins) {
          if (y >= p.nail - 16 && y <= p.bar - 4) {
            const dx = Math.abs(x - p.x);
            if (dx < d) { d = dx; best = { ax: p.i, title: p.name, sub: axDesc(p.name), x: p.x, y: p.nail, off: p.r + 6 }; }
          }
        }
        if (best) return best;
        if (Math.abs(x - B[0]) <= B[1] + 8 && Math.abs(y - B[2]) <= 12) return { ax: -1, title: 'Mathlib', sub: 'External library foundation', x, y: B[2], off: 10 };
        return null;
      };
      const point = q => {
        const f = q && !this.trip && (piece(q) || down(q)), i = f ? f.i : null, tp = q && !f ? findTip(q) : null, w = tp ? tp.title : '';
        el.style.cursor = f ? 'pointer' : '';
        this.litAt = f ? [f.X, f.Y, f.r] : null;
        const ch = i !== this.lit || w !== this.word || (tp?.ax !== this.tip?.ax) || (tp && tp.ax < 0);
        this.lit = i; this.word = w; this.tip = tp;
        if (ch) { o.point(i, w); this.wake(); }
      };
      /* a hand that goes across a thread plucks it: where the thread is seen, and as hard as the hand is fast. Its ends are tied */
      const cross = (a, b) => { for (const { a: e, b: f } of this.lines) {
        const l = Math.hypot(e.X - f.X, e.Y - f.Y) || 1, nx = -(e.Y - f.Y) / l, ny = (e.X - f.X) / l, u = meets(strand(f.X, f.Y, e.X, e.Y), a, b);
        if (u > .03 && u < .97) { const k = this.key(e), h = this.hum.get(k) || { x: 0, v: 0 }; h.v += Math.max(-700, Math.min(700, ((b[0] - a[0]) * nx + (b[1] - a[1]) * ny) * 22)); this.hum.set(k, h); this.wake(); }
      } };
      el.addEventListener('pointerdown', e => { if (e.button) return; const q = pos(e), far = e.pointerType === 'touch' ? 20 : 12, f = piece(q, far) || down(q, far); if (!f) return; this.drag = { x: 0, y: 0, from: q, f, far: 0 }; el.setPointerCapture(e.pointerId); if (e.pointerType === 'mouse') e.preventDefault(); this.wake(); });
      el.addEventListener('pointermove', e => { const q = pos(e), D = this.drag; if (D) { D.x = q[0] - D.from[0]; D.y = q[1] - D.from[1]; D.far = Math.max(D.far, Math.hypot(D.x, D.y)); if (D.far > 6) el.style.cursor = 'grabbing'; return this.wake(); } if (!Flat.moved() || e.pointerType !== 'mouse') return; if (this.mouse && !Shell.calm.matches && !this.trip) cross(this.mouse, q); this.mouse = q; point(q); });
      const drop = e => { const D = this.drag; if (!D) return; this.drag = null; el.style.cursor = ''; this.wake(); if (e.type !== 'pointercancel' && D.far < 6) o.pick(this.wayTo(D.f)); };
      el.addEventListener('pointerup', drop); el.addEventListener('pointercancel', drop); el.addEventListener('pointerleave', () => { this.mouse = null; this.litAt = null; point(null); });
      el.addEventListener('keydown', e => keyWay(e, this.m, this.sel || [], o.pick));
    }
  }
  root.Tree = Tree; root.Mobile = Mobile; Tree.travel = travel; Tree.keyWay = keyWay; Tree.tag = tag; Tree.axDesc = axDesc; Tree.strand = strand; Tree.along = along; Tree.far = far; Tree.meets = meets;
})(window);
