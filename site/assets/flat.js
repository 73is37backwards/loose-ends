/* Flat drawings: a canvas that is painted only while something in it moves and it is on screen. */
(function (root) {
  'use strict';
  const { calm, onTheme } = Shell, TAU = Math.PI * 2, all = [], P = {};
  const clamp = x => x < 0 ? 0 : x > 1 ? 1 : x;
  /* the colours of the style sheet, as the canvas needs them */
  const read = () => { const i = document.createElement('i'); i.hidden = true; document.body.append(i); for (const k of ['ink', 'blue', 'sun', 'red', 'leaf', 'paper', 'soft', 'bg']) { i.style.color = `var(--${k})`; P[k] = getComputedStyle(i).color; } i.remove(); };
  /* untested: a browser may run this before it has the colours of the page; Chrome waits for them */
  read(); addEventListener('load', () => { const was = JSON.stringify(P); read(); if (was !== JSON.stringify(P)) all.forEach(f => f.wake()); }); onTheme(() => { read(); all.forEach(f => f.wake()); });

  /* a value that swings a little when it arrives */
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
  const dot = (g, p, r, c) => { g.fillStyle = c; g.beginPath(); g.arc(p[0], p[1], r, 0, TAU); g.fill(); };
  const line = (g, a, b, w, c) => { g.strokeStyle = c; g.lineWidth = w; g.beginPath(); g.moveTo(a[0], a[1]); g.lineTo(b[0], b[1]); g.stroke(); };
  /* a page that scrolls under a mouse that rests sends the same events as a mouse that moves. Only the second one means something: moved() tells them apart */
  let spot = null, real = false; addEventListener('pointermove', e => { real = e.pointerType !== 'mouse' || !!spot && (spot[0] !== e.screenX || spot[1] !== e.screenY || spot[2] !== e.clientX || spot[3] !== e.clientY); spot = [e.screenX, e.screenY, e.clientX, e.clientY]; }, { capture: true, passive: true }); const moved = () => real;
  root.Flat = Object.assign(Flat, { moved, P, TAU, clamp, dot, line, spring, glide });
})(window);
