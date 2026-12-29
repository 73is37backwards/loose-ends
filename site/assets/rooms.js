/* Interactive covers on experiences.html and next-experience cards. */
(function () {
  'use strict';
  const { P, clamp, swing, rgb, TAU, follow, mix } = Flat, calm = Shell.calm;
  const make = {
    s3(el) {
      let u = 0, go = false; const F = Stage.fan(24), s = new Stage(el, { glass: true, touch: true, model: (t, dt) => { if (go) { const w = u; u = calm.matches ? 1 : Math.min(1, u + dt / 1.65); if (w < 1 && u === 1) s.ripple(0); } return { ...F, fill: .86, busy: go && u < 1, tris: u < 1 ? F.tris.flatMap((q, i) => { const k = Stage.win(u, i, F.tris.length, .35); return k ? [k < 1 ? { ...q, u: swing(k) } : q] : []; }) : F.tris }; } });
      if (!el.closest('a.room')) el.onclick = e => { const i = s.near(e); if (i >= 0) s.ripple(i); };
      return { go() { go = true; s.kick(); } };
    },
    race(el) {
      let u = 0, go = false, sel = 0, last = 0, dim = 0, grow = 0; const M = () => Math.exp((1 - (1 - u) ** 2) * Math.log(400));
      const s = new Seeds(el, { spin: true, model(t, dt) { let busy = false; if (go && u < 1) { u = calm.matches ? 1 : Math.min(1, u + dt / 1.8); busy = true; } if (sel) last = sel; dim = follow(dim, sel ? 1 : 0, dt, 10, .01); grow = sel ? calm.matches ? 1 : Math.min(1, grow + dt / .36) : follow(grow, 0, dt, 10, .01); if (dim !== (sel ? 1 : 0) || (sel ? grow < 1 : grow > 0)) busy = true; return { m: M(), sel: last, on: sel, dim, grow: swing(grow), busy }; } });
      const pk = i => { if (i !== sel) { if (sel) s.leave(sel, grow); if (i) grow = 0; sel = i; s.wake(); } }, at = e => { const r = el.getBoundingClientRect(); return s.hit(e.clientX - r.left, e.clientY - r.top, M()); };
      el.onpointermove = e => { if (e.pointerType !== 'mouse' || Flat.moved()) pk(at(e)); }; el.onpointerleave = () => pk(0);
      if (!el.closest('a.room')) el.onclick = e => { const i = at(e); pk(i === sel ? 0 : i); s.ripple(); };
      return { go() { go = true; s.wake(); } };
    },
    spare(el) {
      const S0 = [new Forms.Round(t => .92 * Math.sign(Math.cos(3 * t + .4))), new Forms.Round(t => .86 * Math.sign(Math.cos(5 * t + .2))), new Forms.Round()], O = new Forms.Round(), B = O.B.slice(), N = Forms.N, UP = Math.PI / 2;
      let u = 0, a = .5, v = 0, go = false, si = 0, mo = 1, fB = O.B.slice(), px = null, ov = false;
      const f = new Flat(el, (g, w, h, t, dt) => {
        if (go && u < 1) u = calm.matches ? 1 : Math.min(1, u + dt / 1.15); if (mo < 1) mo = calm.matches ? 1 : Math.min(1, mo + dt / .55);
        if (go && !calm.matches) { a -= dt * (.32 + v); v = follow(v, 0, dt, 5, .004); }
        const dst = S0[si].B; if (u < 1) Forms.mix(O.B, dst, swing(u), B); else if (mo < 1) Forms.mix(fB, dst, swing(mo), B); else B.set(dst);
        const k = w * .54, C = Math.cos(a), S = Math.sin(a), low = h / 2 + k * (.5 - Forms.reach(B, -UP - a)), at = i => [w / 2 + k * (B[2 * i] * C - B[2 * i + 1] * S), low - k * (B[2 * i] * S + B[2 * i + 1] * C)], b = Math.max(4, w * .018), x = w * .38, y = k / 2 + b / 2;
        g.fillStyle = P.blue; g.beginPath(); for (let i = 0; i < N; i++) { const p = at(i); i ? g.lineTo(...p) : g.moveTo(...p); } g.fill();
        g.strokeStyle = `rgb(${rgb('blue', 'paper', .62).map(Math.round)})`; g.lineWidth = Math.max(1, w * .0026); g.beginPath(); for (let i = 0; i < N / 2; i += 20) { g.moveTo(...at(i)); g.lineTo(...at(i + N / 2)); } g.stroke();
        const i = Math.floor((((-UP - a) % (4 * UP) + 4 * UP) % (4 * UP)) / Forms.STEP); g.strokeStyle = P.sun; g.lineWidth = Math.max(2.5, w * (ov ? .0095 : .007)); g.beginPath(); g.moveTo(...at(i)); g.lineTo(...at((i + N / 2) % N)); g.stroke();
        g.fillStyle = P.ink; g.fillRect(w / 2 - x, h / 2 - y - b / 2, 2 * x, b); g.fillRect(w / 2 - x, h / 2 + y - b / 2, 2 * x, b); return go && !calm.matches;
      });
      el.onpointermove = e => { if (e.pointerType === 'mouse' && !Flat.moved()) return; ov = true; if (px !== null) v = Math.max(-3.2, Math.min(3.2, v + (e.clientX - px) * .045)); px = e.clientX; f.wake(); };
      el.onpointerleave = () => { ov = false; px = null; f.wake(); };
      if (!el.closest('a.room')) el.onclick = () => { fB = B.slice(); si = (si + 1) % 3; mo = 0; v += 1.4; f.wake(); };
      return { go() { go = true; f.wake(); } };
    },
    /* Real 14x4 board (Light.PAPER, 37 pieces, 2 free lamps) and its 546-window pyramid (Light.House(14)).
       Hover a window to see its 4 rectangle corners, hover a blue pair to trace its link, or hover/click either golden lamp to test the 38th piece (396 windows go dark). */
    windows(el) {
      const { House, PAPER, turned, DOT, EMPTY } = Light, H = new House(14), who = turned(PAPER, [5, 8], [1, 2]);
      const lamps = who.flatMap((v, c) => v === EMPTY ? [c] : []), [L0, L1] = lamps, full = [...who]; full[L0] = L1; full[L1] = L0;
      const stOn = H.steps(who), stOff = H.steps(full), maxOn = Math.max(1, stOn.counts.length - 1);
      const W = H.list.map((q, n) => ({ i: q.i, j: q.j, a: q.a, b: q.b, k: q.k, fl: q.floor, x: (q.i + q.j - 13) / 2, on: stOn.when[n] / maxOn, dk: stOff.when[n] < 0, v: 0 }));
      let u = 0, go = false, pl = false, lk = false, p38 = 0, hw = -1, hs = -1, sT = 9, sp = null;
      const lay = (w, h) => {
        const s = w * .053, bh = w * .033, ox = w / 2, yBar = h * .55, yB = h * .595, rh = w * .051;
        return { s, bh, ox, yBar, yB, rh, cx: r => ox + (r - 6.5) * s, cy: a => yB + (a + .5) * rh, wx: q => ox + q.x * s + (q.k % 3 - 1) * s * .29, wy: q => yBar - .022 * w - (q.fl + .5) * bh + (q.k > 2 ? -.23 : .23) * bh };
      };
      const f = new Flat(el, (g, w, h, t, dt) => {
        let busy = false;
        if (go && u < 1) { u = calm.matches ? 1 : Math.min(1, u + dt / 1.45); busy = true; }
        const tp = pl ? 1 : 0; if (p38 !== tp) { p38 = follow(p38, tp, dt, 10, .005); busy = true; }
        if (sT < 1) { sT = Math.min(1, sT + dt * 2.1); busy = true; }
        const L = lay(w, h), { s, bh, ox, yBar, rh, cx, cy, wx, wy } = L;
        const tn = (a, b, k) => `rgb(${rgb(a, b, k).map(Math.round)})`, shut = tn('paper', 'ink', .16), grid = tn('paper', 'ink', .15);
        const pw = s * .23, ph = bh * .36;
        /* 1. All 546 windows of the 13-tier pyramid batched into 2 draw calls (500x fewer canvas calls/frame!) */
        g.fillStyle = shut; g.beginPath();
        for (let n = 0; n < W.length; n++) {
          const q = W[n], want = u < 1 ? swing(clamp((u - q.on * .74) / .22)) : (pl && q.dk ? 0 : 1);
          if (u < 1) q.v = want; else if (q.v !== want) { q.v = follow(q.v, want, dt, pl ? 8 / (1 + q.on * 1.4) : 9 / (1 + q.on * 1.6), .008); busy = true; }
          g.rect(wx(q) - pw / 2, wy(q) - ph / 2, pw, ph);
        }
        g.fill();
        g.fillStyle = P.sun; g.beginPath();
        for (let n = 0; n < W.length; n++) { const q = W[n]; if (q.v > .02) g.rect(wx(q) - pw / 2, wy(q) - ph / 2 + ph * (1 - q.v), pw, ph * q.v); }
        g.fill();
        /* Highlight hovered window */
        const wr = hw >= 0 ? W[hw] : null;
        if (wr) { const x = wx(wr), y = wy(wr); g.strokeStyle = P.ink; g.lineWidth = Math.max(1.5, w * .0036); g.strokeRect(x - pw * .95, y - ph * .95, pw * 1.9, ph * 1.9); }
        /* 2. Crisp datum bar */
        g.fillStyle = P.ink; g.globalAlpha = .85; g.fillRect(ox - 7 * s, yBar, 14 * s, Math.max(1.5, w * .004)); g.globalAlpha = 1;
        /* 3. Real 14x4 board (batched grid & dots; 2 free golden lamps cleanly morph into the 38th blue pair) */
        const hp = hs >= 0 ? (pl ? full[hs] : who[hs]) : -1, ap = hs >= 0 && hp >= 0 ? [hs, hp] : [], k38 = swing(p38);
        g.strokeStyle = grid; g.lineWidth = Math.max(.8, w * .0016); g.beginPath();
        for (let c = 0; c < 56; c++) g.rect(cx(c >> 2) - s * .46, cy(c & 3) - rh * .46, s * .92, rh * .92);
        g.stroke();
        if (wr) {
          g.strokeStyle = P.sun; g.lineWidth = Math.max(1.4, w * .0038); g.beginPath();
          for (const r of [wr.i, wr.j]) for (const a of [wr.a, wr.b]) g.rect(cx(r) - s * .46, cy(a) - rh * .46, s * .92, rh * .92);
          g.stroke();
        }
        g.fillStyle = P.red; g.beginPath();
        for (let c = 0; c < 56; c++) if (who[c] === DOT) { const x = cx(c >> 2), y = cy(c & 3); g.moveTo(x + s * .3, y); g.arc(x, y, s * .3, 0, TAU); }
        g.fill();
        for (let c = 0; c < 56; c++) {
          const r = c >> 2, a = c & 3, x = cx(r), y = cy(a), v = who[c], isP = ap.includes(c), isL = c === L0 || c === L1;
          if (isL) {
            if (1 - k38 > .02) { const z = .64 * (1 - k38); g.fillStyle = P.sun; g.fillRect(x - s * z / 2, y - rh * z / 2, s * z, rh * z); }
            if (k38 > .02) { const o = c === L0 ? L1 : L0, q = Math.atan2((o & 3) - a, (o >> 2) - r), rd = s * .33 * k38; g.fillStyle = isP ? P.sun : P.blue; g.beginPath(); g.arc(x + Math.cos(q) * s * .07 * k38, y + Math.sin(q) * s * .07 * k38, rd, q + Math.PI / 2, q + 1.5 * Math.PI); g.closePath(); g.fill(); }
          } else if (v >= 0) {
            const q = Math.atan2((v & 3) - a, (v >> 2) - r);
            g.fillStyle = isP ? P.sun : P.blue; g.beginPath(); g.arc(x + Math.cos(q) * s * .07, y + Math.sin(q) * s * .07, s * .33, q + Math.PI / 2, q + 1.5 * Math.PI); g.closePath(); g.fill();
          }
        }
        /* 4. Live connecting arc when hovering any pair (or when the 38th piece joins the 2 lamps) */
        const linkPair = ap.length === 2 ? ap : (k38 > .2 ? [L0, L1] : null);
        if (linkPair) {
          const [c1, c2] = linkPair, x1 = cx(c1 >> 2), y1 = cy(c1 & 3), x2 = cx(c2 >> 2), y2 = cy(c2 & 3), mx = (x1 + x2) / 2, my = (y1 + y2) / 2 - Math.min(w * .09, Math.hypot(x2 - x1, y2 - y1) * .32);
          g.strokeStyle = ap.length === 2 ? P.sun : P.red; g.globalAlpha = ap.length === 2 ? .8 : .65 * k38; g.lineWidth = Math.max(1.4, w * .0032);
          g.beginPath(); g.moveTo(x1, y1); g.quadraticCurveTo(mx, my, x2, y2); g.stroke(); g.globalAlpha = 1;
          if (sp && sT < 1 && ap.length === 2) { const us = swing(sT), i1 = 1 - us; g.fillStyle = P.sun; g.beginPath(); g.arc(i1 * i1 * x1 + 2 * i1 * us * mx + us * us * x2, i1 * i1 * y1 + 2 * i1 * us * my + us * us * y2, w * .01, 0, TAU); g.fill(); }
        }
        return busy;
      });
      el.onpointermove = e => {
        if (e.pointerType === 'mouse' && !Flat.moved()) return;
        const r = el.getBoundingClientRect(), mx = e.clientX - r.left, my = e.clientY - r.top, L = lay(r.width, r.height);
        let nw = -1, ns = -1, best = L.s * .55;
        if (my < L.yBar) { W.forEach((q, n) => { const d = Math.hypot(mx - L.wx(q), my - L.wy(q)); if (d < best) { best = d; nw = n; } }); }
        else { const rw = Math.round((mx - L.ox) / L.s + 6.5), cl = Math.floor((my - L.yB) / L.rh); if (rw >= 0 && rw < 14 && cl >= 0 && cl < 4) ns = rw * 4 + cl; }
        if (nw !== hw || ns !== hs) {
          hw = nw; hs = ns;
          if (!lk) pl = ns === L0 || ns === L1;
          const v = ns >= 0 ? (pl ? full[ns] : who[ns]) : -1;
          if (v >= 0) { sp = [ns, v]; sT = 0; }
          f.wake();
        }
      };
      el.onpointerleave = () => { hw = hs = -1; if (!lk) pl = false; f.wake(); };
      if (!el.closest('a.room')) el.onclick = () => { u = 1; lk = !lk; pl = lk; f.wake(); };
      return { go() { go = true; f.wake(); } };
    },
    circle(el) {
      const N = 210, cuts = [0, 24, 43, 73, 91, 118, 130, 165, 186], c = Array.from({ length: N }, (_, i) => cuts.filter(v => v <= i).length % 2), col = x => c[((Math.floor(x) % N) + N) % N];
      let turn = .03, ov = false, held = null, br = 1;
      const r = new Ring(el, (g, w, h, R, dt) => { if (!calm.matches) turn = (turn + dt * (ov ? .008 : .02)) % 1; Ring.seven(g, w, h, R, turn, i => col((turn + i / 7) * N), Circle.trap(i => col((turn + i / 7) * N))); }, { spin: true, pad: 10 });
      r.set(c.map(() => 0));
      const idx = e => { const b = el.getBoundingClientRect(); return ((Math.floor(Math.atan2(e.clientX - b.left - b.width / 2, b.top + b.height / 2 - e.clientY) / TAU * N) % N) + N) % N; };
      const pt = i => { for (let q = -5; q <= 5; q++) c[((i + q) % N + N) % N] = br; r.set(c, i); };
      el.onpointerenter = () => { ov = true; r.wake(); }; el.onpointerleave = () => { ov = false; held = null; r.wake(); };
      if (!el.closest('a.room')) { el.onpointerdown = e => { if (!e.button) { const i = idx(e); br = 1 - c[i]; held = i; pt(i); } }; el.onpointermove = e => { if (held !== null) { const i = idx(e); if (i !== held) { held = i; pt(i); } } }; el.onpointerup = el.onpointercancel = () => { held = null; }; }
      return { go: () => r.set(c, 60) };
    }
  };
  document.querySelectorAll('canvas[data-room]').forEach(el => { const s = make[el.dataset.room](el); new IntersectionObserver((L, o) => { if (L.some(e => e.isIntersecting)) { o.disconnect(); s.go(); } }, { threshold: .25 }).observe(el); });
})();
