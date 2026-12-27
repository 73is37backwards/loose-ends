/* The numbers from 1 on as the seeds of a sunflower. Number i sits at the angle i × 137.5° and at the distance √i, so the crowd
   stays even at any size. model() gives { m, sel, dim, grow, keys, busy }: how many are shown and which one is explained. */
(function (root) {
  'use strict';
  const { P, TAU, dot, follow } = Flat, GA = Math.PI * (3 - Math.sqrt(5)), R = Race;
  const COS = new Float32Array(R.LIM + 2), SIN = new Float32Array(R.LIM + 2), ROOT = new Float32Array(R.LIM + 2); for (let i = 1; i <= R.LIM + 1; i++) { COS[i] = Math.cos(i * GA) * Math.sqrt(i - .5); SIN[i] = Math.sin(i * GA) * Math.sqrt(i - .5); ROOT[i] = Math.sqrt(i - .5); }
  /* the flower turns a little as it grows, as if the new numbers wound it up */
  const wind = m => .3 * Math.log(Math.max(1, m) / 40);
  const kind = i => i === 1 ? 3 : R.gold[i] ? 1 : R.blue[i] ? 2 : 0;
  const LIST = [[], [], []]; for (let i = 1; i <= R.LIM; i++) LIST[kind(i) % 3 || (i === 1 ? 2 : 0)].push(i);
  class Seeds {
    /* spin: the flower never stops turning, slowly, except while one of its numbers is explained */
    constructor(el, { model, spin = false }) { Object.assign(this, { el, spin, turn: 0, pace: 0, top: 0, full: 0, wave: 0, old: null, age: new Float32Array(R.LIM + 2), lum: new Float32Array(R.LIM + 2).fill(1) }); this.f = new Flat(el, (g, w, h, t, dt) => this.draw(g, w, h, model(t, dt), dt)); }
    wake() { this.f.wake(); }
    /* the flower fills the disc, and the numbers that are coming in count as far as they reach: none is ever cut by the edge */
    unit(m) { let far = Math.sqrt(Math.max(1, m)) + .72; for (let i = Math.min(this.full + 1, this.top); i && i <= this.top; i++) far = Math.max(far, ROOT[i] + .76 * Flat.swing(this.age[i])); return (Math.min(this.f.w, this.f.h) / 2 * .955) / far; }
    axes(m) { const c = this.unit(m), a = wind(m) + this.turn; return [Math.cos(a) * c, Math.sin(a) * c]; }
    at(i, m) { const [K, Q] = this.axes(m); return [this.f.w / 2 + COS[i] * K - SIN[i] * Q, this.f.h / 2 + SIN[i] * K + COS[i] * Q]; }
    hit(x, y, m) { const c = this.unit(m), [K, Q] = this.axes(m); let best = 0, d = Math.max(c * .9, 9) ** 2; x -= this.f.w / 2; y -= this.f.h / 2; for (let i = 1; i <= m; i++) { const a = COS[i] * K - SIN[i] * Q - x, b = SIN[i] * K + COS[i] * Q - y, q = a * a + b * b; if (q < d) { d = q; best = i; } } return best; }
    /* a wave runs through the flower, from the middle to the edge */
    ripple() { if (!Shell.calm.matches) { this.wave = 1e-6; this.wake(); } }
    /* the lines of the number that was explained go back into it */
    leave(i, grow) { this.old = grow > 0 && !Shell.calm.matches ? { i, grow } : null; }
    /* every number swells for a moment after it comes in, whatever the rest does. Up to `full` all of them have their size */
    grown(m, dt) {
      const top = Math.min(R.LIM, Math.ceil(m)), step = !this.top || Shell.calm.matches ? 1 : dt / .32; let busy = false; for (let i = top + 1; i <= this.top; i++) this.age[i] = 0; this.full = Math.min(this.full, top); this.top = top;
      for (let i = this.full + 1; i <= top; i++) { this.age[i] = Math.min(1, this.age[i] + step); if (this.age[i] < 1) busy = true; else if (i === this.full + 1) this.full = i; } return busy;
    }
    draw(g, w, h, { m, sel = 0, on = 0, dim = 0, grow = 0, keys = false, busy = false }, dt) {
      if (this.grown(m, dt)) busy = true; if (this.spin && !Shell.calm.matches) { this.pace = follow(this.pace, on ? 0 : .05, dt, 3.5, .0004); this.turn = (this.turn + this.pace * dt) % TAU; if (this.pace) busy = true; }
      const c = this.unit(m), r = c * .72, X = w / 2, Y = h / 2, top = this.top, big = r > 8, [K, Q] = this.axes(m), px = i => X + COS[i] * K - SIN[i] * Q, py = i => Y + SIN[i] * K + COS[i] * Q;
      if (this.wave) { this.wave += dt * 1.1; if (this.wave > 1.3) this.wave = 0; else busy = true; } const front = this.wave * Math.sqrt(m), broad = Math.sqrt(m) * .12, beat = i => { const d = (ROOT[i] - front) / broad; return d > -2.5 && d < 2.5 ? 1 + .5 * Math.exp(-d * d) : 1; };
      const size = i => { const s = i <= this.full ? 1 : Flat.swing(this.age[i]); return r * (this.wave ? s * beat(i) : s); };
      if (this.old && (this.old.grow -= dt / .3) <= 0) this.old = null; if (this.old) busy = true;
      const lit = i => sel && sel % i === 0, put = (i, a) => Seeds.seed(g, [px(i), py(i)], size(i), i, a, a, 0, Math.min(1, r - 8));
      if (big) for (let i = 1; i <= top; i++) { const to = on && on % i ? .18 : 1, a = this.lum[i] = follow(this.lum[i], to, dt, 9, .01); if (a !== to) busy = true; put(i, a); }
      else {   /* a crowd: one path for each colour */
        const paint = (k, a, only) => { g.globalAlpha = a; g.fillStyle = k === 1 ? P.sun : k === 2 ? P.blue : P.ink; g.beginPath(); for (const i of LIST[k]) { if (i > top) break; if (only && only % i) continue; const x = px(i), y = py(i), s = size(i); if (s < 2.6) g.rect(x - s * .88, y - s * .88, s * 1.76, s * 1.76); else { g.moveTo(x + s, y); g.arc(x, y, s, 0, TAU); } } g.fill(); };
        for (const k of [0, 1, 2]) paint(k, (k ? 1 : .16) * (1 - .82 * dim)); if (this.old && dim) for (const k of [0, 1, 2]) paint(k, (k ? 1 : .3) * dim * this.old.grow, this.old.i); if (dim && sel) for (const k of [0, 1, 2]) paint(k, (k ? 1 : .3) * dim, sel); g.globalAlpha = 1;
      }
      /* a line runs from the number to each of its divisors, and stops at the edge of both. The divisors lie over the lines */
      const s0 = Math.max(r, 7) * 1.16, rays = (n, u, a) => { const o = [px(n), py(n)], D = R.divisors(n); g.globalAlpha = a; g.strokeStyle = P.ink; g.lineWidth = Math.max(1.5, Math.min(3, r * .16)); g.beginPath(); for (const d of D) if (d < n) { const b = [px(d), py(d)], L = Math.hypot(b[0] - o[0], b[1] - o[1]), u0 = Math.min(.5, s0 / L), u1 = Math.max(.5, 1 - r * 1.1 / L), v = u0 + (u1 - u0) * u; g.moveTo(o[0] + (b[0] - o[0]) * u0, o[1] + (b[1] - o[1]) * u0); g.lineTo(o[0] + (b[0] - o[0]) * v, o[1] + (b[1] - o[1]) * v); } g.stroke(); g.globalAlpha = 1; if (big) for (const d of D) if (d <= top) { dot(g, [px(d), py(d)], r * 1.12, P.paper); put(d, this.lum[d]); } return o; };
      if (this.old && this.old.i <= m && this.old.i !== sel) rays(this.old.i, Flat.swing(this.old.grow), Math.min(1, this.old.grow * 2));
      if (sel && (dim || grow) && sel <= m) {
        const show = Math.min(1, dim * 1.2), a = rays(sel, grow, show); g.globalAlpha = show; g.lineWidth = Math.max(2.5, r * .16); g.strokeStyle = keys ? P.red : P.ink; g.beginPath(); g.arc(a[0], a[1], s0, 0, TAU); g.stroke();
        if (!big) { const t = String(sel); g.font = '700 17px Schibsted, sans-serif'; const W = g.measureText(t).width + 16, side = a[1] < Y ? 1 : -1, y = a[1] + side * (s0 + 20), x = Math.max(X - w / 2 + W / 2, Math.min(X + w / 2 - W / 2, a[0])); g.fillStyle = P.ink; g.fillRect(x - W / 2, y - 14, W, 28); g.fillStyle = P.paper; Flat.label(g, t, x, y, 17, 700); }
        g.globalAlpha = 1;
      }
      return busy;
    }
  }
  /* one number as a dot; the number 1 is gold with a blue ring. as: 1 or 2 forces the colour of the number 1, which has both */
  Seeds.seed = (g, p, r, i, a, ta = 1, as = 0, label = 1) => {
    const k = as && i === 1 ? as : kind(i); if (r <= 0) return; g.globalAlpha = a;
    if (k === 3) { dot(g, p, r, P.blue); dot(g, p, r * .74, P.sun); }
    else { if (!k) g.globalAlpha = a * .07; dot(g, p, r, k === 1 ? P.sun : k === 2 ? P.blue : P.ink); }
    if (label > 0 && r > 7) { const t = String(i); g.globalAlpha = ta * label * (k ? 1 : .6); const faint = a < .5; g.fillStyle = faint || !k ? P.ink : k === 2 ? P.paper : '#1b1d21'; Flat.label(g, t, p[0], p[1], r * [1.1, 1, .82, .64, .5][t.length - 1]); }
    g.globalAlpha = 1;
  };
  root.Seeds = Seeds;
})(window);
