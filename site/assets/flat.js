/* Flat drawings: a canvas that is painted only while something in it moves and it is on screen. */
(function (root) {
  'use strict';
  const { calm, onTheme } = Shell, TAU = Math.PI * 2, all = [], P = {}, RGB = {};
  const clamp = x => x < 0 ? 0 : x > 1 ? 1 : x, ease = x => { x = clamp(x); return x < .5 ? 4 * x * x * x : 1 - Math.pow(-2 * x + 2, 3) / 2; }, out = x => 1 - Math.pow(1 - clamp(x), 3), mix = (a, b, k) => a + (b - a) * k;
  /* the colours of the style sheet, as the canvas needs them */
  const read = () => { const i = document.createElement('i'); i.hidden = true; document.body.append(i); for (const k of ['ink', 'blue', 'sun', 'red', 'leaf', 'paper', 'soft', 'bg']) { i.style.color = `var(--${k})`; P[k] = getComputedStyle(i).color; RGB[k] = P[k].match(/[\d.]+/g).slice(0, 3).map(Number); } i.remove(); };
  /* untested: a browser may run this before it has the colours of the page; Chrome waits for them */
  read(); addEventListener('load', () => { const was = JSON.stringify(P); read(); if (was !== JSON.stringify(P)) all.forEach(f => f.wake()); }); onTheme(() => { read(); all.forEach(f => f.wake()); });

  /* a colour between two of them; a value on its way to another, at the same pace on any screen; and one that swings a little when it arrives */
  const blend = (a, b, k) => k >= 1 ? P[b] : `rgb(${RGB[a].map((v, i) => Math.round(v + (RGB[b][i] - v) * Math.max(0, k))).join()})`;
  const rgb = (a, b, k = 0) => k <= 0 ? RGB[a] : k >= 1 ? RGB[b] : RGB[a].map((v, i) => v + (RGB[b][i] - v) * k);
  const follow = (x, to, dt, rate = 12, eps = .002) => calm.matches || Math.abs(to - x) < eps ? to : x + (to - x) * (1 - Math.exp(-dt * rate));
  const spring = (o, to, dt, k = 520, c = 30) => { if (calm.matches) { o.x = to; o.v = 0; return false; } for (let i = 0; i < 2; i++) { o.v += ((to - o.x) * k - o.v * c) * dt / 2; o.x += o.v * dt / 2; } if (Math.abs(to - o.x) + Math.abs(o.v) * .05 > .004) return true; o.x = to; o.v = 0; return false; };

  /* a value that starts gently, arrives gently and never swings: it keeps its speed when the goal changes */
  const glide = (o, to, dt, rate, eps = .002) => { if (calm.matches) { o.x = to; o.v = 0; return false; } const x = o.x - to, a = (o.v + rate * x) * dt, e = Math.exp(-rate * dt); o.x = to + (x + a) * e; o.v = (o.v - rate * a) * e; if (Math.abs(o.x - to) > eps || Math.abs(o.v) > eps * 5) return true; o.x = to; o.v = 0; return false; };

  /* the window has gone to a screen with finer or coarser pixels: the size in the page is the same, so no observer says so. What moves sees it at its next step */
  const sharp = () => Math.min(devicePixelRatio, 2), pixels = () => matchMedia(`(resolution: ${devicePixelRatio}dppx)`).addEventListener('change', () => { all.forEach(f => f.wake()); pixels(); }, { once: true }); pixels();

  class Flat {
    constructor(el, draw, sized) {
      this.el = el; this.g = el.getContext('2d'); this.draw = draw; this.raf = 0; this.near = false; this.w = 0; all.push(this);
      this.fit = (w, h) => { const d = sharp(); if (!w || !h) return; this.w = w; this.h = h; this.d = d; el.width = Math.round(w * d); el.height = Math.round(h * d); this.paint(performance.now(), 0); if (sized) sized(); this.wake(); };
      new ResizeObserver(([e]) => this.fit(e.contentRect.width, e.contentRect.height)).observe(el);
      new IntersectionObserver(L => { this.near = L[L.length - 1].isIntersecting; if (this.near) this.wake(); }).observe(el);
    }
    wake() { if (!this.raf && this.near && this.w) { this.last = 0; this.raf = requestAnimationFrame(t => this.step(t)); } }
    step(t) { this.raf = 0; if (this.d !== sharp()) return this.fit(this.w, this.h); const dt = this.last ? Math.min(.05, (t - this.last) / 1000) : 0; if (this.paint(t, dt) && this.near) { this.last = t; /* what is drawn may have asked for the next frame already: there is only one */ if (!this.raf) this.raf = requestAnimationFrame(t => this.step(t)); } }
    /* a box may end within a point of the screen: the drawing is stretched to the whole points of its canvas, so that its last row and column are full */
    paint(t, dt) { const { g, el } = this; g.setTransform(el.width / this.w, 0, 0, el.height / this.h, 0, 0); g.clearRect(0, 0, this.w, this.h); return this.draw(g, this.w, this.h, t, dt); }
  }
  /* position a (0..1, clockwise from the top) on a circle of radius r around the middle */
  const on = (w, h, a, r) => [w / 2 + Math.sin(a * TAU) * r, h / 2 - Math.cos(a * TAU) * r];
  const dot = (g, p, r, c) => { g.fillStyle = c; g.beginPath(); g.arc(p[0], p[1], r, 0, TAU); g.fill(); };
  const line = (g, a, b, w, c) => { g.strokeStyle = c; g.lineWidth = w; g.beginPath(); g.moveTo(a[0], a[1]); g.lineTo(b[0], b[1]); g.stroke(); };
  const poly = (g, L) => { g.beginPath(); L.forEach((p, i) => i ? g.lineTo(p[0], p[1]) : g.moveTo(p[0], p[1])); g.closePath(); };
  /* a triangle is woven by a thread. Its loose end leaves the first corner, goes round the second and runs to the third; what it sweeps on the way is the
     triangle. The end moves along both sides at one pace. p: the corners in the unit circle, u: how much of the way is done, 0..1 */
  const thread = (p, u) => { const at = (a, b, k) => [mix(a[0], b[0], k), mix(a[1], b[1], k)], A = Math.hypot(p[1][0] - p[0][0], p[1][1] - p[0][1]), B = Math.hypot(p[2][0] - p[1][0], p[2][1] - p[1][1]), s = u * (A + B); if (s < A) { const q = at(p[0], p[1], s / A); return [p[0], q, q]; } return [p[0], p[1], at(p[1], p[2], Math.min(1, (s - A) / B))]; };
  /* gentle at both ends, and never slow in between */
  const swing = u => { u = clamp(u); return u * u * (3 - 2 * u); };
  /* a number in the middle of its circle: by its ink, not by the box of the letters. Half the height of a figure of the font is .3516 em. */
  const INK = new Map(), label = (g, t, x, y, size, weight = 650) => {
    t = String(t); size = Math.round(size * 2) / 2; g.font = `${weight} ${size}px Schibsted, sans-serif`; g.textAlign = 'left'; g.textBaseline = 'alphabetic'; let c = INK.get(t);
    if (c === undefined) { const m = g.measureText(t); c = (m.actualBoundingBoxRight - m.actualBoundingBoxLeft) / 2 / size; if (document.fonts.check('650 16px Schibsted')) INK.set(t, c); } g.fillText(t, x - c * size, y + .3516 * size);
  };
  /* a machine without a graphics card pretends to have one: then the 2D canvas is faster */
  const slow = g => /swiftshader|llvmpipe|software|basic render/i.test(g.getParameter((g.getExtension('WEBGL_debug_renderer_info') || {}).UNMASKED_RENDERER_WEBGL || g.RENDERER));
  /* a page that scrolls under a mouse that rests sends the same events as a mouse that moves. Only the second one means something: moved() tells them apart */
  let spot = null, real = false; addEventListener('pointermove', e => { real = e.pointerType !== 'mouse' || !!spot && (spot[0] !== e.screenX || spot[1] !== e.screenY || spot[2] !== e.clientX || spot[3] !== e.clientY); spot = [e.screenX, e.screenY, e.clientX, e.clientY]; }, { capture: true, passive: true }); const moved = () => real;
  root.Flat = Object.assign(Flat, { moved, slow, P, rgb, label, TAU, clamp, ease, out, mix, on, dot, line, poly, blend, follow, spring, glide, thread, swing });

  /* A ring painted in two colours. set() repaints only the tiles that change, in a wave from `from`. */
  class Ring {
    constructor(el, inside, { spin = false, pad = 0 } = {}) { this.m = 0; this.c = []; this.o = []; this.t0 = []; this.spin = spin; this.in = inside; this.pad = pad; this.el = el; this.f = new Flat(el, (g, w, h, t, dt) => this.draw(g, w, h, t, dt)); }
    set(c, from = 0) {
      const t = performance.now(), m = c.length, fresh = m !== this.m; if (fresh) { this.m = m; this.o = Array.from(c); this.t0 = new Array(m).fill(-1); this.c = Array.from(c); }
      else for (let i = 0; i < m; i++) if (c[i] !== this.c[i]) { this.o[i] = this.c[i]; this.c[i] = c[i]; const d = Math.abs(((i - from + m / 2) % m + m) % m - m / 2); this.t0[i] = calm.matches ? -1 : t + d / m * 520; }
      this.wake();
    }
    wake() { this.f.wake(); }
    R() { return Math.max(0, Math.min(this.f.w, this.f.h) / 2 - this.pad); }
    draw(g, w, h, t, dt) {
      const R = this.R(), a = R * .985, b = R * .8, W = a - b, r = (a + b) / 2, m = this.m, C = [P.blue, P.sun]; let busy = false; if (!m) return false;
      const now = i => this.t0[i] >= 0 && t < this.t0[i] + 260 ? this.o[i] : this.c[i], arc = (i, k, rad, wide, c) => { g.strokeStyle = c; g.lineWidth = wide; g.beginPath(); g.arc(w / 2, h / 2, rad, (i / m - .25) * TAU - .0015, (k / m - .25) * TAU + .0015); g.stroke(); };
      /* one stroke for every run of equal tiles */
      let s = 0; while (s < m && now(s) === now((s + m - 1) % m)) s++; if (s === m) arc(0, m, r, W, C[now(0)]); else for (let i = 0; i < m;) { let k = 1; const c = now((s + i) % m); while (i + k < m && now((s + i + k) % m) === c) k++; arc(s + i, s + i + k, r, W, C[c]); i += k; }
      for (let i = 0; i < m; i++) if (this.t0[i] >= 0) { const u = (t - this.t0[i]) / 260; if (u >= 1) { this.t0[i] = -1; continue; } busy = true; if (u > 0) { const e = out(u) * W; arc(i, i + 1, b + e / 2, e, C[this.c[i]]); } }
      if (this.in) busy = this.in(g, w, h, R, dt, t) || busy; return busy || (this.spin && !calm.matches);
    }
  }
  /* seven points, the lines between them, and the triangle that has one colour */
  Ring.seven = (g, w, h, R, turn, col, k, grow = 1) => {
    const p = [0, 1, 2, 3, 4, 5, 6].map(i => on(w, h, turn + i / 7, R * .7)), C = [P.blue, P.sun], L = k >= 0 ? Circle.LINES[k] : [];
    g.globalAlpha = .3; g.strokeStyle = P.ink; g.lineWidth = Math.max(.8, R * .004); g.beginPath(); for (let i = 0; i < 7; i++) for (let j = i + 1; j < 7; j++) { g.moveTo(p[i][0], p[i][1]); g.lineTo(p[j][0], p[j][1]); } g.stroke();
    if (k >= 0) { const c = C[col(L[0])]; g.globalAlpha = .9 * grow; g.fillStyle = c; poly(g, L.map(i => p[i])); g.fill(); } g.globalAlpha = 1;
    p.forEach((q, i) => { const hit = L.includes(i), r = R * (hit ? .05 + .018 * grow : .05); if (hit) dot(g, q, r + R * .016, P.paper); dot(g, q, r, C[col(i)]); });
  };
  root.Ring = Ring;
})(window);
