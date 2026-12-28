/* The drawings on the page of experiences and on the links between them. */
(function () {
  'use strict';
  const make = {
    s3(el) { let u = 0, go = false; const F = Stage.fan(24), s = new Stage(el, { glass: true, touch: true, model: (t, dt) => { if (go) { const was = u; u = Shell.calm.matches ? 1 : Math.min(1, u + dt / 2); if (was < 1 && u === 1) s.ripple(0); } return { ...F, fill: .86, busy: go && u < 1, tris: u < 1 ? F.tris.flatMap((q, i) => { const k = Stage.win(u, i, F.tris.length, .3); return k ? [k < 1 ? { ...q, p: Stage.thread(q.v.map(v => Stage.spot(F.pos(v))), Stage.swing(k)) } : q] : []; }) : F.tris }; } }); return { go() { go = true; s.kick(); } }; },
    race(el) { let u = 0, go = false; const s = new Seeds(el, { spin: true, model: (t, dt) => { if (go) u = Shell.calm.matches ? 1 : Math.min(1, u + dt / 3.4); return { m: Math.exp((1 - (1 - u) ** 2) * Math.log(400)), busy: go && u < 1 }; } }); return { go() { go = true; s.wake(); } }; },
    /* a wheel that is not round turns between a board and a table, and both stay where they are */
    spare(el) {
      const { P, rgb, swing } = Flat, R = new Forms.Round(t => .92 * Math.sign(Math.cos(3 * t + .4))), O = new Forms.Round(), B = O.B.slice(), N = Forms.N, UP = Math.PI / 2; let u = 0, a = .5, go = false;
      const f = new Flat(el, (g, w, h, t, dt) => {
        if (go) { u = Shell.calm.matches ? 1 : Math.min(1, u + dt / 1.8); a -= Shell.calm.matches ? 0 : dt * .32; } Forms.mix(O.B, R.B, swing(u), B); const k = w * .54, C = Math.cos(a), S = Math.sin(a), low = h / 2 + k * (.5 - Forms.reach(B, -UP - a)), at = i => [w / 2 + k * (B[2 * i] * C - B[2 * i + 1] * S), low - k * (B[2 * i] * S + B[2 * i + 1] * C)], b = Math.max(4, w * .018), x = w * .38, y = k / 2 + b / 2;
        g.fillStyle = P.blue; g.beginPath(); for (let i = 0; i < N; i++) { const p = at(i); i ? g.lineTo(...p) : g.moveTo(...p); } g.fill(); g.strokeStyle = `rgb(${rgb('blue', 'paper', .62).map(Math.round)})`; g.lineWidth = Math.max(1, w * .0026); g.beginPath(); for (let i = 0; i < N / 2; i += 20) { g.moveTo(...at(i)); g.lineTo(...at(i + N / 2)); } g.stroke();
        const i = Math.floor((((-UP - a) % (4 * UP) + 4 * UP) % (4 * UP)) / Forms.STEP); g.strokeStyle = P.sun; g.lineWidth = Math.max(2.5, w * .007); g.beginPath(); g.moveTo(...at(i)); g.lineTo(...at((i + N / 2) % N)); g.stroke(); g.fillStyle = P.ink; g.fillRect(w / 2 - x, h / 2 - y - b / 2, 2 * x, b); g.fillRect(w / 2 - x, h / 2 + y - b / 2, 2 * x, b); return go && !Shell.calm.matches;
      }); return { go() { go = true; f.wake(); } };
    },
    /* A small house with all its windows lit, and under it a board with one free place at the end of the row: a lamp. One more piece comes along and hops onto it. The blinds come down
       window by window, it hops off again and goes away, and the light comes back: at rest only the house and its board are there. The board is a real one, of 5 rows and 2 columns, and the light on it is calculated */
    windows(el) {
      const { P, clamp, swing, rgb, TAU } = Flat, { House, read, DOT, EMPTY } = Light, H = new House(5), who = read('* * o o  A * o o  B A o o  C B o o  o C o o') /* two of its four columns are not used */, last = 16, full = [...who], FROM = .5, HOP = 1.8, IN = 2.35, OUT = 4.1, BACK = 4.65, END = 6.2; full[last] = DOT;
      const on = H.steps(who).when, off = H.steps(full).when, WIDE = 1.2, TALL = .94, STEP = .98, R = .4, row = [.68, 1.64], panes = H.list.flatMap((q, n) => q.k ? [] : [{ x: ((q.i + q.j) / 2 - 2) * WIDE, y: -.07 - (q.floor + .5) * TALL, on: on[n], dark: off[n] < 0, far: 4 - (q.i + q.j) / 2 + q.floor * .6 }]); let u = 0, go = false;
      const f = new Flat(el, (g, w, h, t, dt) => {
        if (go) u = Shell.calm.matches ? END : Math.min(END, u + dt); const s = w / 7.9, X = x => w / 2 + x * s, Y = y => h / 2 + (y + .72) * s, tint = (a, b, k) => `rgb(${rgb(a, b, k).map(Math.round)})`, dark = Shell.isDark(), wall = dark ? tint('paper', 'ink', .17) : P.ink, shut = dark ? tint('paper', 'ink', .3) : tint('ink', 'paper', .24), box = (x, y, a, b) => g.fillRect(X(x) - a * s, Y(y) - b * s, 2 * a * s, 2 * b * s), disc = (x, y, r) => { g.beginPath(); g.arc(X(x), Y(y), r * s, 0, TAU); g.fill(); };
        g.fillStyle = wall; for (let d = 0; d < 4; d++) box(0, -.05 - (d + .5) * TALL, (4 - d) * WIDE / 2, TALL / 2 + .02); g.fillStyle = P.ink; box(0, 0, 2.86, .07);
        /* a blind comes down over each window, first where the lamp is; it goes up in the order in which the light spreads */
        for (const q of panes) { const c = q.dark ? swing(clamp((u - IN - q.far * .12) / .4)) - swing(clamp((u - BACK - .05 - q.on * .16 - q.far * .06) / .4)) : 0; const x = X(q.x - .4), y = Y(q.y - .3), W = .8 * s, V = .6 * s; if (c < 1) { g.fillStyle = P.sun; g.fillRect(x, y + V * c, W, V * (1 - c)); } if (c > 0) { g.fillStyle = shut; g.fillRect(x, y, W, V * c); } g.fillStyle = wall; box(q.x, q.y, .025, .31); }
        who.forEach((v, c) => { const a = c & 3, r = c >> 2; if (a > 1) return; const x = (r - 2) * STEP, y = row[a]; g.fillStyle = v === DOT ? P.red : v === EMPTY ? P.sun : tint('paper', 'ink', .1); disc(x, y, R); if (v >= 0) { const q = Math.atan2((v & 3) - a, (v >> 2) - r); g.fillStyle = P.blue; g.beginPath(); g.arc(X(x), Y(y), R * s, q + Math.PI / 2, q + 1.5 * Math.PI); g.closePath(); g.fill(); } });
        /* it rolls up from outside, waits, hops there and back, and rolls away */
        const roll = 1 - (1 - clamp((u - FROM) / .9)) ** 3, a = clamp((u - HOP) / (IN - HOP)), b = clamp((u - OUT) / (BACK - OUT)), k = b > 0 ? b : a, gone = clamp((u - BACK - .3) / .9) ** 3; if (u > FROM && u < END) { g.fillStyle = P.red; disc((2 + (1 - a + b)) * STEP + (1 - roll + gone) * 2, row[0] - 2.4 * k * (1 - k), R * (1 + .35 * k * (1 - k))); }
        return go && u < END;
      }); return { go() { go = true; f.wake(); } };
    },
    circle(el) {
      const N = 210, cuts = [0, 24, 43, 73, 91, 118, 130, 165, 186], c = Array.from({ length: N }, (_, i) => cuts.filter(v => v <= i).length % 2), col = x => c[((Math.floor(x) % N) + N) % N]; let turn = .03;
      const r = new Ring(el, (g, w, h, R, dt) => { turn = (turn + dt * .02) % 1; Ring.seven(g, w, h, R, turn, i => col((turn + i / 7) * N), Circle.trap(i => col((turn + i / 7) * N))); }, { spin: true, pad: 10 }); r.set(c.map(() => 0)); return { go: () => r.set(c, 60) };
    }
  };
  document.querySelectorAll('canvas[data-room]').forEach(el => { const s = make[el.dataset.room](el); new IntersectionObserver((L, o) => { if (L.some(e => e.isIntersecting)) { o.disconnect(); s.go(); } }, { threshold: .25 }).observe(el); });
})();
