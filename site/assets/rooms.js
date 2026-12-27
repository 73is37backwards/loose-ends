/* The drawings on the page of experiences and on the links between them. */
(function () {
  'use strict';
  const make = {
    s3(el) { let u = 0, go = false; const F = Stage.fan(24), s = new Stage(el, { glass: true, touch: true, model: (t, dt) => { if (go) { const was = u; u = Shell.calm.matches ? 1 : Math.min(1, u + dt / 2); if (was < 1 && u === 1) s.ripple(0); } return { ...F, fill: .86, busy: go && u < 1, tris: u < 1 ? F.tris.flatMap((q, i) => { const k = Stage.win(u, i, F.tris.length, .3); return k ? [k < 1 ? { ...q, p: Stage.thread(q.v.map(v => Stage.spot(F.pos(v))), Stage.swing(k)) } : q] : []; }) : F.tris }; } }); return { go() { go = true; s.kick(); } }; },
    race(el) { let u = 0, go = false; const s = new Seeds(el, { spin: true, model: (t, dt) => { if (go) u = Shell.calm.matches ? 1 : Math.min(1, u + dt / 3.4); return { m: Math.exp((1 - (1 - u) ** 2) * Math.log(400)), busy: go && u < 1 }; } }); return { go() { go = true; s.wake(); } }; },
    circle(el) {
      const N = 210, cuts = [0, 24, 43, 73, 91, 118, 130, 165, 186], c = Array.from({ length: N }, (_, i) => cuts.filter(v => v <= i).length % 2), col = x => c[((Math.floor(x) % N) + N) % N]; let turn = .03;
      const r = new Ring(el, (g, w, h, R, dt) => { turn = (turn + dt * .02) % 1; Ring.seven(g, w, h, R, turn, i => col((turn + i / 7) * N), Circle.trap(i => col((turn + i / 7) * N))); }, { spin: true, pad: 10 }); r.set(c.map(() => 0)); return { go: () => r.set(c, 60) };
    }
  };
  document.querySelectorAll('canvas[data-room]').forEach(el => { const s = make[el.dataset.room](el); new IntersectionObserver((L, o) => { if (L.some(e => e.isIntersecting)) { o.disconnect(); s.go(); } }, { threshold: .25 }).observe(el); });
})();
