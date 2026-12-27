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
    /* the board of the paper and its house, from near. The last piece opens and comes down on the two free squares, the windows that need them go dark, and it comes out again */
    windows(el) {
      const { P, clamp, mix } = Flat, { House, PAPER, DOT, EMPTY } = Light, H = new House(14), who = Light.turned(PAPER, [6, 8], [1, 0]), [a, b] = [who.indexOf(EMPTY), who.lastIndexOf(EMPTY)], all = [...who]; all[a] = b; all[b] = a;
      const on = H.steps(who).when, stay = H.steps(all).when, FALL = .7, HIT = 1.25, UP = 3, END = 4.9, tall = .82; let u = 0, go = false;
      const f = new Flat(el, (g, w, h, t, dt) => {
        /* the wall is dark and the squares are light in both themes */ const [wall, tile] = Shell.isDark() ? ['paper', 'ink'] : ['ink', 'paper']; if (go) u = Shell.calm.matches ? END : Math.min(END, u + dt); const s = w / 7.3, x = r => w / 2 + (r - 7) * s, y = v => h * .53 + v * s, high = u < HIT ? 1 - clamp((u - FALL) / (HIT - FALL)) ** 2 : 1 - (1 - clamp((u - UP) / .7)) ** 3;
        /* half of a pair looks at the angle t. In the air it has a light edge */
        const piece = (r, v, t, k = 1, edge = 0) => { g.fillStyle = P.blue; g.beginPath(); g.arc(x(r + Math.cos(t) * .115 * k), y(v + Math.sin(t) * .115 * k), .37 * s * k, t + Math.PI / 2, t + 1.5 * Math.PI); g.closePath(); if (edge) { g.strokeStyle = P[tile]; g.lineWidth = .13 * s; g.lineJoin = 'round'; g.stroke(); } g.fill(); };
        g.fillStyle = P[wall]; g.fillRect(0, 0, w, h); H.list.forEach((q, i) => { const X = (q.i + q.j) / 2 + (q.k % 3 - 1) * .304, Y = -.16 - (q.floor + (q.k > 2 ? .74 : .26)) * tall, late = on[i] * .06; if (Y < -4.4) return; const shut = stay[i] < 0 ? clamp((u - HIT - late) * 6) - clamp((u - UP - .2 - late) * 6) : 0, W = .254 * s, V = .33 * s; g.fillStyle = `rgb(${Flat.rgb(wall, tile, .16).map(Math.round)})`; if (shut) g.fillRect(x(X) - W / 2, y(Y) - V / 2, W, V); g.fillStyle = P.sun; g.fillRect(x(X) - W / 2, y(Y) - V / 2, W, V * (1 - shut)); });
        who.forEach((v, c) => { const r = c >> 2, k = (c & 3) + .5; g.fillStyle = v === EMPTY && high > .1 ? P.sun : P[tile]; g.beginPath(); g.roundRect(x(r) - .46 * s, y(k) - .46 * s, .92 * s, .92 * s, .05 * s); g.fill(); if (v === DOT) { g.fillStyle = P.red; g.beginPath(); g.arc(x(r), y(k), .325 * s, 0, Flat.TAU); g.fill(); } else if (v >= 0) piece(r, k, Math.atan2((v & 3) - (c & 3), (v >> 2) - r)); });
        const at = c => [c >> 2, (c & 3) + .5], [p, q] = [at(a), at(b)], T = Math.atan2(q[1] - p[1], q[0] - p[0]), e = 1 - high ** 2, k = mix(1.5, 1, e); for (const [m, t] of [[p, T], [q, T + Math.PI]]) piece(mix(7 - Math.cos(t) * .15 * k, m[0], e), mix(-1.75 - Math.sin(t) * .15 * k, m[1], e), t, k, 1); return go && u < END;
      }); return { go() { go = true; f.wake(); } };
    },
    circle(el) {
      const N = 210, cuts = [0, 24, 43, 73, 91, 118, 130, 165, 186], c = Array.from({ length: N }, (_, i) => cuts.filter(v => v <= i).length % 2), col = x => c[((Math.floor(x) % N) + N) % N]; let turn = .03;
      const r = new Ring(el, (g, w, h, R, dt) => { turn = (turn + dt * .02) % 1; Ring.seven(g, w, h, R, turn, i => col((turn + i / 7) * N), Circle.trap(i => col((turn + i / 7) * N))); }, { spin: true, pad: 10 }); r.set(c.map(() => 0)); return { go: () => r.set(c, 60) };
    }
  };
  document.querySelectorAll('canvas[data-room]').forEach(el => { const s = make[el.dataset.room](el); new IntersectionObserver((L, o) => { if (L.some(e => e.isIntersecting)) { o.disconnect(); s.go(); } }, { threshold: .25 }).observe(el); });
})();
