/* The numbers from 1 on as the seeds of a sunflower. Number i sits at the angle i × 137.5° and at the distance √i, so the crowd
   stays even at any size. model() gives { m, sel, dim, grow, keys, busy }: how many are shown and which one is explained. */
(function (root) {
  'use strict';
  const { P, TAU, dot } = Flat, GA = Math.PI * (3 - Math.sqrt(5)), R = Race;
  const COS = new Float32Array(R.LIM + 2), SIN = new Float32Array(R.LIM + 2), ROOT = new Float32Array(R.LIM + 2); for (let i = 1; i <= R.LIM + 1; i++) { COS[i] = Math.cos(i * GA) * Math.sqrt(i - .5); SIN[i] = Math.sin(i * GA) * Math.sqrt(i - .5); ROOT[i] = Math.sqrt(i - .5); }
  const kind = i => i === 1 ? 3 : R.gold[i] ? 1 : R.blue[i] ? 2 : 0;
  const LIST = [[], [], []]; for (let i = 1; i <= R.LIM; i++) LIST[kind(i) % 3 || (i === 1 ? 2 : 0)].push(i);
  class Seeds {
    constructor(el, { model }) { this.el = el; this.f = new Flat(el, (g, w, h, t, dt) => this.draw(g, w, h, model(t, dt))); }
    wake() { this.f.wake(); }
    unit(m) { return (Math.min(this.f.w, this.f.h) / 2 * .955) / (Math.sqrt(Math.max(1, m)) + .72); }
    at(i, m) { const c = this.unit(m); return [this.f.w / 2 + COS[i] * c, this.f.h / 2 + SIN[i] * c]; }
    hit(x, y, m) { const c = this.unit(m); let best = 0, d = Math.max(c * .9, 9) ** 2; x -= this.f.w / 2; y -= this.f.h / 2; for (let i = 1; i <= m; i++) { const a = COS[i] * c - x, b = SIN[i] * c - y, q = a * a + b * b; if (q < d) { d = q; best = i; } } return best; }
    draw(g, w, h, { m, sel = 0, dim = 0, grow = 0, keys = false, busy = false }) {
      const c = this.unit(m), r = c * .72, X = w / 2, Y = h / 2, top = Math.min(R.LIM, Math.ceil(m)), big = r > 8;
      const size = i => i > m ? r * Math.max(0, m - i + 1) : r;
      /* the lines go over the faded numbers and under the divisors */
      const lit = i => sel && sel % i === 0, put = (i, a) => Seeds.seed(g, [X + COS[i] * c, Y + SIN[i] * c], size(i), i, a, a, 0, Math.min(1, r - 8));
      if (big) { for (let i = 1; i <= top; i++) if (!dim || !lit(i)) put(i, 1 - .82 * dim); }
      else {   /* a crowd: one path for each colour */
        const paint = (k, a, only) => { g.globalAlpha = a; g.fillStyle = k === 1 ? P.sun : k === 2 ? P.blue : P.ink; g.beginPath(); for (const i of LIST[k]) { if (i > top) break; if (only && sel % i) continue; const x = X + COS[i] * c, y = Y + SIN[i] * c, s = size(i); if (s < 2.6) g.rect(x - s * .88, y - s * .88, s * 1.76, s * 1.76); else { g.moveTo(x + s, y); g.arc(x, y, s, 0, TAU); } } g.fill(); };
        for (const k of [0, 1, 2]) paint(k, (k ? 1 : .16) * (1 - .82 * dim)); if (dim && sel) for (const k of [0, 1, 2]) paint(k, (k ? 1 : .3) * dim, true); g.globalAlpha = 1;
      }
      if (big && dim && !(grow > 0)) for (const d of R.divisors(sel)) if (d <= top) put(d, 1);
      if (sel && grow > 0 && sel <= m) {
        const a = [X + COS[sel] * c, Y + SIN[sel] * c]; g.globalAlpha = Math.min(1, dim * 1.2); g.strokeStyle = P.ink; g.lineWidth = Math.max(1.5, Math.min(3, r * .16)); g.beginPath();
        /* a line runs from the number to each of its divisors, and stops at the edge of both */
        const s0 = Math.max(r, 7) * 1.16; for (const d of R.divisors(sel)) if (d < sel) { const b = [X + COS[d] * c, Y + SIN[d] * c], L = Math.hypot(b[0] - a[0], b[1] - a[1]), u0 = Math.min(.5, s0 / L), u1 = Math.max(.5, 1 - r * 1.1 / L), u = u0 + (u1 - u0) * grow; g.moveTo(a[0] + (b[0] - a[0]) * u0, a[1] + (b[1] - a[1]) * u0); g.lineTo(a[0] + (b[0] - a[0]) * u, a[1] + (b[1] - a[1]) * u); } g.stroke(); g.globalAlpha = 1; if (big) for (const d of R.divisors(sel)) if (d <= top) { dot(g, [X + COS[d] * c, Y + SIN[d] * c], r * 1.12, P.paper); put(d, 1); } g.globalAlpha = Math.min(1, dim * 1.2);
        g.lineWidth = Math.max(2.5, r * .16); g.strokeStyle = keys ? P.red : P.ink; g.beginPath(); g.arc(a[0], a[1], s0, 0, TAU); g.stroke();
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
