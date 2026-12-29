(function () {
  'use strict';
  const $ = s => document.querySelector(s), R = Race, { calm, tray, press, put, words } = Shell, { P, TAU, dot, line, follow, clamp, out } = Flat, LOG = Math.log(R.LIM), at = v => Math.max(1, Math.min(R.LIM, Math.round(Math.exp(v / 1000 * LOG)))), back = n => Math.log(n) / LOG * 1000, num = n => n.toLocaleString('en-US');

  /* ---- 1. the numbers in a spiral. n is where the race is, m what is shown: everything draws in as the crowd grows ---- */
  const FIRST = 40;
  let n = FIRST, m = calm.matches ? FIRST : 1, run = null, sel = 0, dim = 0, grow = 0, last = 0, keys = false, aimed = 0, rest = null;
  /* a run starts gently and ends gently. soft: the part of it, at each end, in which its pace changes */
  const gait = (u, s) => u < s ? u * u / (2 * s * (1 - s)) : u > 1 - s ? 1 - (1 - u) ** 2 / (2 * s * (1 - s)) : (u - s / 2) / (1 - s);
  const seed = new Seeds($('#sun'), {
    spin: true, model(t, dt) {
      let busy = false;
      if (run) { const was = Math.log(m); run.u = clamp(run.u + dt * 1000 / run.ms); m = Math.exp(run.a + (run.b - run.a) * gait(run.u, run.soft)); if (dt) run.pace = (Math.log(m) - was) / dt; n = Math.round(m); if (run.u >= 1) { m = n; if (!run.quiet) seed.ripple(); halt(); if (rest) aim(near(rest)); } else busy = true; tell(); }
      else { const l = follow(Math.log(m), Math.log(n), dt, 11, .0004); m = l === Math.log(n) ? n : Math.exp(l); busy = m !== n; }
      if (sel) last = sel; dim = follow(dim, sel ? 1 : 0, dt, 9, .01); grow = sel ? calm.matches ? 1 : Math.min(1, grow + dt / .42) : follow(grow, 0, dt, 9, .01); if (dim !== (sel ? 1 : 0) || (sel ? grow < 1 : grow > 0)) busy = true;
      return { m, sel: last, on: sel, dim, grow: Flat.swing(grow), keys, busy };
    }
  });
  /* while a hand is on the slider its mark stays under the hand */
  const far = $('#far'); let sliding = false;
  function tell() { $('#upto').textContent = num(n); $('#nb').textContent = num(R.A[n]); $('#ng').textContent = num(R.T[n]); if (!sliding) put(far, back(n)); far.setAttribute('aria-valuetext', num(n)); }
  function why() {
    const d = R.tau[sel], live = $('#live'); if (!sel) return words(live);
    if (sel === 1) words(live, '1 has 1 divisor. 1 divides 1, and they share only 1: it is gold and blue at once.');
    else if (R.gold[sel]) words(live, '{0} has {1} divisors. {1} divides {0}, so it is gold.', num(sel), d);
    else if (R.blue[sel]) words(live, '{0} has {1} divisors. {1} and {0} share only 1, so it is blue.', num(sel), d);
    else words(live, '{0} has {1} divisors. {1} does not divide {0} but shares {2} with it, so it is neither.', num(sel), d, R.gcd(sel, d));
  }
  /* a note by hand beside the flower, for who has a pointer: written with a felt pen, and gone after a moment or as soon as anything is touched */
  const note = (() => {
    /* each letter: its width and its strokes, on a line at 100 */
    const G = {P: [60,'M15 12C12 40 11 72 8 105', 'M3 21C22 3 59 5 57 32C55 57 28 63 12 60'], o: [47,'M31 51C13 47 4 66 7 84C10 103 34 104 42 86C49 68 42 50 23 50'], i: [17,'M9 53C8 70 7 86 11 99', 'M11 27L13 30'], n: [50,'M7 52C9 68 9 84 7 100C10 78 18 52 31 52C46 52 38 82 47 99'], t: [38,'M19 20C17 48 13 78 19 93C23 102 31 101 37 94', 'M1 51C13 48 25 46 39 45'], a: [51,'M39 59C34 46 13 48 7 70C3 92 18 104 29 94C38 86 41 70 41 54C40 72 40 91 50 98'], u: [50,'M7 52C4 72 4 99 20 98C34 97 40 74 41 52C40 70 40 90 49 98'], m: [75,'M7 53C9 70 8 86 6 100C9 78 16 53 26 53C37 53 34 78 34 99C36 76 44 52 55 52C69 52 61 84 71 98'], b: [47,'M10 6C8 40 6 70 8 95C16 105 42 102 43 76C43 51 20 50 9 71'], e: [45,'M8 77C22 77 40 70 38 58C35 46 12 48 7 72C3 97 24 106 43 91'], r: [34,'M8 52C9 70 9 86 7 100C9 76 18 53 34 56'], '!': [18,'M16 6C14 34 11 54 8 75', 'M6 96L8 98']}, NS = 'http://www.w3.org/2000/svg', probe = document.createElementNS(NS, 'path'), f = x => x.toFixed(1);
    /* the pen is broad when it goes down and thin when it goes across or up, and light where it lands and leaves. No letter is twice the same. A stroke is a list of points, each with its width */
    const ink = (d, at, seed) => {
      probe.setAttribute('d', d); const L = probe.getTotalLength(), n = Math.max(3, Math.ceil(L / 3.2)), Q = [], W = []; for (let i = 0; i <= n; i++) { const q = probe.getPointAtLength(L * i / n); Q.push(at(q.x + 1.5 * Math.sin(q.y * .045 + seed * 2.1), q.y + 1.7 * Math.sin(q.x * .06 + seed * 1.3))); }
      for (let i = 0; i <= n; i++) { const a = Q[Math.max(0, i - 1)], b = Q[Math.min(n, i + 1)], s = L * i / n; W.push(10.5 * (.66 + .42 * Math.abs(Math.sin(Math.atan2(b[1] - a[1], b[0] - a[0]) + .5))) * (L < 8 ? 1.15 : Math.min(1, .62 + s / 16) * Math.min(1, .42 + (L - s) / 26))); }
      return Q.map((q, i) => { const N = W.slice(Math.max(0, i - 2), i + 3); return [...q, N.reduce((a, b) => a + b) / N.length]; });
    };
    /* the part of a stroke from u to v */
    const trace = (P, u, v) => {
      const n = P.length - 1, a = u * n, b = v * n; if (b <= a) return ''; const at = k => { const i = Math.min(n - 1, Math.floor(k)); return P[i].map((x, j) => x + (P[i + 1][j] - x) * (k - i)); }, Q = [at(a)]; for (let i = Math.floor(a) + 1; i < b; i++) Q.push(P[i]); Q.push(at(b));
      return Q.map((q, i) => { const r = f(q[2] / 2), z = f(q[2]); let d = `M${f(q[0] - q[2] / 2)} ${f(q[1])}a${r} ${r} 0 1 1 ${z} 0a${r} ${r} 0 1 1 -${z} 0z`; if (i) { const p = Q[i - 1], h = 2 * Math.hypot(q[0] - p[0], q[1] - p[1]) || 1, x = (q[1] - p[1]) / h, y = (p[0] - q[0]) / h; d += `M${f(p[0] + x * p[2])} ${f(p[1] + y * p[2])}L${f(q[0] + x * q[2])} ${f(q[1] + y * q[2])}L${f(q[0] - x * q[2])} ${f(q[1] - y * q[2])}L${f(p[0] - x * p[2])} ${f(p[1] - y * p[2])}z`; } return d; }).join('');
    };
    const BOX = [-20, -50, 780, 280], TIP = [711, 52]; let el = null, L = [], end = 0, next = 0, read = 0, state = '';
    function build() {
      el = document.createElementNS(NS, 'svg'); el.setAttribute('class', 'scrawl'); el.setAttribute('viewBox', BOX.join(' ')); el.setAttribute('aria-hidden', 'true'); L = []; let k = 0, t = 0;
      const add = (d, at, seed, pause) => { /* its points are found when its turn comes: all of them at once would hold up a frame */ const s = { get P() { const P = ink(d, at, seed); Object.defineProperty(this, 'P', { value: P }); return P; } }, p = s.p = document.createElementNS(NS, 'path'); el.append(p); probe.setAttribute('d', d); s.t = t += pause * .7; s.ms = 28 + probe.getTotalLength() * .28; t += s.ms; s.u = s.v = 0; L.push(s); };
      for (const [s, X, Y] of [['Point at', 34, 0], ['a number!', 0, 104]]) { let x = X, gap = 90; for (const c of s) { if (c === ' ') { x += 30; gap = 80; continue; } k++; const [w, ...D] = G[c], r = .045 * Math.sin(k * 2.4), z = 1 + .06 * Math.sin(k * 1.7), y = Y + 100 + 3.4 * Math.sin(k * 1.9 + 1) - x * .075, C = Math.cos(r), N = Math.sin(r), x0 = x + w / 2; for (const d of D) { add(d, (a, b) => { const u = (a - w / 2) * z, v = (b - 100) * z; return [x0 + u * C - v * N, y + u * N + v * C]; }, k * 1.37, gap); gap = 22; } x += w * z + 7; } }
      const same = (a, b) => [a, b]; add('M462 150C520 196 640 190 706 62', same, 3, 160); add('M664 84C684 78 700 68 711 52C714 76 722 96 736 110', same, 5, 60); seed.el.parentElement.append(el); return t;
    }
    /* the tip of the arrow is just outside the disc, below on the left */
    function place() { const c = seed.el, r = c.offsetWidth / 2, a = c.getBoundingClientRect(), b = c.parentElement.getBoundingClientRect(), k = r * .00176; el.style.width = BOX[2] * k + 'px'; el.style.left = a.left - b.left + r - .574 * (r + 14) - (TIP[0] - BOX[0]) * k + 'px'; el.style.top = a.top - b.top + r + .819 * (r + 14) - (TIP[1] - BOX[1]) * k + 'px'; }
    /* one value of every stroke goes to 1, each in its time */
    const sweep = (key, over) => { const t0 = performance.now(), own = el, S = L; (function step(now) { if (el !== own || key === 'v' && state !== 'here') return; let left = false; S.forEach((s, i) => { const [t, ms] = key === 'v' ? [s.t, s.ms] : [i * 11, 260], u = clamp((now - t0 - t) / ms); if (u < 1) left = true; if (u !== s[key]) { s[key] = u; s.p.setAttribute('d', trace(s.P, Flat.swing(s.u), Flat.swing(s.v))); } }); if (left) requestAnimationFrame(step); else if (over) over(); })(t0); };
    return {
      get state() { return state; },
      move() { if (state !== 'here') return; if (innerWidth <= 860) this.leave(); else place(); },
      /* it is written when the flower rests. Who starts the race before has it when the race is over */
      ask(ms) { if (state) return; clearTimeout(next); next = setTimeout(() => this.write(), ms); },
      write() {
        if (!state && scrollY > innerHeight / 3) { /* who comes back up has it then */ addEventListener('scroll', () => this.ask(400), { passive: true, once: true }); return; }
        if (state || sel || run || innerWidth <= 860 || !matchMedia('(hover:hover) and (pointer:fine)').matches) return; state = 'here'; if (el) el.remove(); const t = calm.matches ? build() * 0 : build(); place(); read = performance.now() + t + 1200;
        if (calm.matches) L.forEach(s => { s.v = 1; s.p.setAttribute('d', trace(s.P, 0, 1)); }); else sweep('v'); end = setTimeout(() => this.leave(), t + 5500);
      },
      /* known: a number has been chosen, so that there is nothing left to say. Without it, a note that had no time to be read comes back */
      leave(known = true) {
        clearTimeout(next); if (state !== 'here') { if (known) state = 'gone'; return; } state = known || performance.now() > read ? 'gone' : ''; clearTimeout(end); const e = el; if (calm.matches) return e.remove(); sweep('u', () => e.remove());
      }
    };
  })();
  addEventListener('resize', () => note.move());
  /* a run that is stopped by hand comes to rest a little further on */
  function halt() { if (run && run.u < 1) { n = Math.min(R.LIM, Math.round(m * Math.exp(run.pace / 11))); run = null; tell(); } run = null; $('#run').textContent = n === R.LIM ? 'Run it again' : 'Run the race'; why(); note.ask(400); }
  function go(a, b, ms, quiet) { if (!quiet) note.leave(false); if (calm.matches) { n = m = b; tell(); halt(); seed.wake(); return; } sel = 0; run = { a: Math.log(a), b: Math.log(b), ms, quiet, u: 0, pace: 0, soft: quiet ? .5 : .16 }; if (!quiet) $('#run').textContent = 'Pause'; why(); seed.wake(); }
  function pick(i) { if (i) note.leave(); if (run && i) { halt(); } if (i === sel) return; if (sel) seed.leave(sel, grow); if (i) grow = 0; sel = i; why(); seed.wake(); }
  $('#run').onclick = () => { if (run && !run.quiet) return halt(); const a = n >= R.LIM ? 1 : n; go(a, R.LIM, 850 + 4000 * (1 - Math.log(a) / LOG)); };
  /* a mark that is held does not run away: the race waits for the hand */
  far.addEventListener('pointerdown', () => { if (run) halt(); });
  far.oninput = () => { const v = +far.value; note.leave(false); sliding = true; if (run) halt(); note.ask(1200); sel = 0; keys = false; n = at(v); tell(); sliding = false; $('#run').textContent = n === R.LIM ? 'Run it again' : 'Run the race'; why(); seed.wake(); };
  const el = seed.el, near = e => { const r = el.getBoundingClientRect(); return seed.hit(e.clientX - r.left, e.clientY - r.top, m); };
  /* a number is explained when the pointer has rested on it for a moment: on the way to another one, nothing starts */
  let settle = 0, leave = 0; const forget = () => { clearTimeout(settle); clearTimeout(leave); settle = leave = 0; };
  function aim(i) { if (i === aimed) return; aimed = i; clearTimeout(settle); settle = 0; if (i === sel) return forget(); if (i) settle = setTimeout(() => { forget(); pick(i); }, 75); if (sel && !leave) leave = setTimeout(() => { leave = 0; pick(0); }, 150); }
  /* while the numbers run none is explained; the one under a mouse that came to rest meanwhile is, when they stop */
  el.addEventListener('pointermove', e => { if (e.pointerType !== 'mouse' || !Flat.moved()) return; rest = e; if (!run) { keys = false; aim(near(e)); } });
  el.addEventListener('pointerleave', e => { rest = null; if (e.pointerType === 'mouse' && !keys) aim(0); });
  el.addEventListener('click', e => { keys = false; forget(); const i = near(e); aimed = i; pick(i === sel && e.pointerType !== 'mouse' ? 0 : i); });
  el.addEventListener('keydown', e => { const d = { ArrowRight: 1, ArrowUp: 10, ArrowLeft: -1, ArrowDown: -10 }[e.key]; if (e.key === 'Escape') return pick(0); if (!d) return; e.preventDefault(); keys = true; pick(Math.max(1, Math.min(n, (sel || (d > 0 ? 0 : n + 1)) + d))); });
  el.addEventListener('blur', () => { keys = false; pick(0); });
  tell(); if (!calm.matches) { n = 1; tell(); go(1, FIRST, 1350, true); } else { why(); note.ask(900); }

  /* ---- 2. rows of numbers: where each colour can be ---- */
  let mode = 0, from = 0; const ROWS = 12, X = [], bar = [0, 0];
  const cells = new Flat($('#cells'), (g, w, h, t, dt) => {
    const cols = w / h > 1.1 ? 16 : 12, s = w / cols, r = s * .36; let busy = false;
    /* the columns rise from below */
    for (const k of [1, 2]) { const to = mode === k ? 1 : 0; bar[k - 1] = follow(bar[k - 1], to, dt, 10, .003); if (bar[k - 1] !== to) busy = true; if (bar[k - 1] > 0) { g.globalAlpha = k === 1 ? .34 : .2; g.fillStyle = k === 1 ? P.sun : P.blue; for (let c = 1; c <= cols; c++) if (k === 1 ? c % 4 === 0 : c % 2) g.fillRect((c - 1) * s, h * (1 - bar[k - 1]), s, h * bar[k - 1]); } }
    g.globalAlpha = 1; g.textAlign = 'center'; g.textBaseline = 'middle';
    for (let i = 1; i <= cols * ROWS; i++) {
      const c = (i - 1) % cols, y = Math.floor((i - 1) / cols), p = [(c + .5) * s, (y + .5) * s], q = X[i] || (X[i] = { a: 1, x: 0, o: 0 }), later = calm.matches || t - from > (c + y) * 12;
      const show = mode === 0 || (mode === 1 ? R.gold[i] : R.sure(i)) ? 1 : 0, cross = mode === 2 && i % 2 && !R.sure(i) ? 1 : 0, odd = mode === 1 && R.room(i) && i % 4 ? 1 : 0;
      if (later) { q.a = follow(q.a, show, dt, 14, .01); q.x = follow(q.x, cross, dt, 14, .01); q.o = follow(q.o, odd, dt, 14, .01); } if (q.a !== show || q.x !== cross || q.o !== odd) busy = true;
      Seeds.seed(g, p, r * (.72 + .28 * q.a), i, .12 + .88 * q.a, Math.max(.45, q.a), mode === 1 && i > 1 ? 1 : mode === 2 && i > 1 ? 2 : 0);
      if (q.o > 0) { g.globalAlpha = q.o; g.strokeStyle = P.sun; g.lineWidth = s * .07; g.beginPath(); g.arc(p[0], p[1], r * 1.2, -TAU / 4, -TAU / 4 + TAU * q.o); g.stroke(); g.globalAlpha = 1; }
      if (q.x > 0) line(g, [p[0] - r, p[1] + r], [p[0] - r + 2 * r * q.x, p[1] + r - 2 * r * q.x], Math.max(2, s * .06), P.red);
    }
    return busy;
  });
  const where = $('#where'), told = [...$('#told').children]; tray(where);
  [...where.querySelectorAll('button')].forEach((b, i) => b.onclick = () => { mode = i; from = performance.now(); press(where, b); told.forEach((x, k) => x.hidden = k !== i); cells.wake(); });

  /* ---- 3. the whole race: shares of blue and gold, the floor and the roof ---- */
  let cut = R.FROM, seen = calm.matches ? 1 : 0, show = cut, aside = 0, tags = [];
  /* the drawing keeps a margin on every side, wide enough for the marker and for the names of the lines */
  const room = w => w < 600 ? { l: 38, r: 18, t: 16, b: 36 } : { l: 50, r: 130, t: 16, b: 40 };
  const roof = v => .25 + 2 / Math.sqrt(v), floor = v => .375 - .5 / Math.sqrt(v) - .5 / v, share = F => v => { const i = Math.floor(v), k = v - i; return F[i] / i * (1 - k) + (i < R.LIM ? F[i + 1] / (i + 1) * k : 0); };
  const plot = new Flat($('#plot'), (g, w, h, t, dt) => {
    const small = w < 600, { l, r, t: top, b } = room(w), W = w - l - r, H = h - b - top, x = v => l + Math.log(v) / LOG * W, y = s => top + (1 - s) * H, foot = y(0); let busy = false;
    if (seen < 1 && dt) seen = Math.min(1, seen + dt / 1.1); if (seen < 1) busy = true; const end = l + Flat.ease(seen) * W;
    show = Math.exp(follow(Math.log(show), Math.log(cut), dt, 24, .001)); if (Math.abs(Math.log(show / cut)) > .001) busy = true; else show = cut;
    /* a curve as a list of points: every whole number while they are far apart, then one per pixel */
    const curve = (f, whole) => { const L = []; for (let i = 0; i <= W; i++) { const v = Math.exp(i / W * LOG); if (whole && v < 60) continue; L.push([l + i, y(clamp(f(v)))]); } if (whole) L.unshift(...Array.from({ length: 59 }, (_, i) => [x(i + 1), y(f(i + 1))])); return L; };
    const upto = L => { const k = L.findIndex(p => p[0] > end); if (k < 0) return L; if (!k) return []; const [a, c] = [L[k - 1], L[k]], u = (end - a[0]) / (c[0] - a[0]); return [...L.slice(0, k), [end, a[1] + (c[1] - a[1]) * u]]; };
    const trail = L => { g.beginPath(); L.forEach((p, i) => i ? g.lineTo(p[0], p[1]) : g.moveTo(p[0], p[1])); };
    const up = upto(curve(roof)), low = upto(curve(floor)), T = upto(curve(share(R.T), true)), A = upto(curve(share(R.A), true)), size = small ? 13 : 15;

    /* the space that the proof leaves to each colour */
    for (const [L, base, c, a] of [[up, foot, P.sun, .2], [low, y(1), P.blue, .14]]) if (L.length > 1) { trail(L); g.lineTo(L[L.length - 1][0], base); g.lineTo(L[0][0], base); g.closePath(); g.globalAlpha = a; g.fillStyle = c; g.fill(); } g.globalAlpha = 1;
    /* scales & subtle Desmos-style coordinate gridlines (explicit logarithmic x-axis + quarter-fraction y-axis) */
    g.font = `600 ${size}px Schibsted, sans-serif`; g.textBaseline = 'alphabetic'; const put = (txt, X, Y, side, c = P.soft) => { g.textAlign = side; g.fillStyle = c; g.fillText(txt, X, Y + size * .3516); };
    for (const v of [10, 100, 1000]) { g.globalAlpha = .12; line(g, [x(v), top], [x(v), foot], 1, P.soft); }
    g.save(); g.setLineDash([4, 4]); g.globalAlpha = .34; line(g, [x(R.FROM), top], [x(R.FROM), foot], 1.5, P.ink); g.restore();
    for (const [s, txt] of [[1, '1'], [.75, '¾'], [.5, '½'], [.25, '¼'], [0, '0']]) { g.globalAlpha = s ? .16 : .7; line(g, [l, y(s)], [l + W, y(s)], s ? 1 : 1.5, P.soft); g.globalAlpha = 1; put(txt, l - 12, y(s), 'right'); }
    g.globalAlpha = .7; line(g, [l, top], [l, foot], 1.5, P.soft); g.globalAlpha = 1;
    for (const v of small ? [1, 10, 100, R.FROM, 10000] : [1, 10, 100, R.FROM, 1000, 10000]) { line(g, [x(v), foot], [x(v), foot + 7], 1.5, v === R.FROM ? P.ink : P.soft); put(num(v), x(v) + (small && v === 10000 ? r : 0), foot + (small ? 22 : 24), small && v === 10000 ? 'right' : 'center', v === R.FROM ? P.ink : P.soft); }
    /* the two limits of the proof: round points at the same distance from each other all along the curve */
    const D = small ? 8 : 9, rd = small ? 1.5 : 1.8; for (const [L, c] of [[up, P.sun], [low, P.blue]]) { g.fillStyle = c; g.beginPath(); let left = 0; for (let i = 1; i < L.length; i++) { const [p, q] = [L[i - 1], L[i]], d = Math.hypot(q[0] - p[0], q[1] - p[1]); if (p[1] === q[1] && (p[1] === y(1) || p[1] === foot)) continue; for (; left <= d; left += D) { const X = p[0] + (q[0] - p[0]) * left / d, Y = p[1] + (q[1] - p[1]) * left / d; g.moveTo(X + rd, Y); g.arc(X, Y, rd, 0, TAU); } left -= d; } g.fill(); }
    /* the race itself */
    g.lineJoin = g.lineCap = 'round'; g.lineWidth = small ? 3 : 4; for (const [L, c] of [[T, P.sun], [A, P.blue]]) { trail(L); g.strokeStyle = c; g.stroke(); } g.lineCap = 'butt';
    /* every line has its name at its end */
    const a = clamp(seen * 8 - 7), names = [[share(R.A), 'blue', 'ink'], [floor, 'floor for blue', 'soft'], [roof, 'roof for gold', 'soft'], [share(R.T), 'gold', 'ink']];
    /* on a phone the names are inside the drawing, and make way while the marker is over them */
    if (small) { tags = names.map(([f, txt], i) => { const w = g.measureText(txt).width; return [l + W - 4 - w, y(f(R.LIM)) + [-28, -14, 14, -14][i], w]; }); const to = seen >= 1 && x(show) > Math.min(...tags.map(q => q[0])) - 12 ? 1 : 0; aside = follow(aside, to, dt, 18, .01); if (aside !== to) busy = true; }
    if (a) { g.globalAlpha = a * (1 - aside); names.forEach(([f, txt, c], i) => put(txt, small ? tags[i][0] : l + W + 20, small ? tags[i][1] : y(f(R.LIM)), 'left', P[c])); g.globalAlpha = 1; }
    if (seen >= 1) { const X = x(show); line(g, [X, top], [X, foot], 2, P.ink); for (const [F, k] of [[R.A, P.blue], [R.T, P.sun]]) { const p = [X, y(share(F)(Math.min(R.LIM, Math.max(1, show))))]; dot(g, p, 10, P.ink); dot(g, p, 7, k); } }
    return busy;
  });
  function read() {
    const i = cut, d = R.A[i] - R.T[i]; $('#pn').textContent = num(i); $('#pb').textContent = num(R.A[i]); $('#pg').textContent = num(R.T[i]);
    const say = $('#psay'); if (i >= R.FROM) words(say, 'The proof alone gives at least {0} blue numbers and at most {1} gold ones.', num(Math.ceil(R.floor(i))), num(R.roof(i)));
    else words(say, i >= 4 ? 'Below 441 the lead of blue is checked by counting. Six comparisons are enough.' : d < 0 ? 'Gold leads, for the only time.' : 'A tie. The prediction starts at 4.');
  }
  const slide = $('#at'); put(slide, back(cut)); slide.oninput = () => { cut = at(+slide.value); read(); plot.wake(); }; read();
  { const e = plot.el; const to = ev => { const r = e.getBoundingClientRect(), m = room(r.width); cut = at(clamp((ev.clientX - r.left - m.l) / (r.width - m.l - m.r)) * 1000); put(slide, back(cut)); read(); plot.wake(); }; e.addEventListener('pointermove', ev => { if (ev.pointerType === 'mouse' ? Flat.moved() : ev.pressure) to(ev); }); e.addEventListener('pointerdown', to); }

  window.__race = { R, note, get n() { return n; }, get m() { return m; }, get sel() { return sel; }, get running() { return !!run; }, get mode() { return mode; }, get cut() { return cut; }, seed, plot, chart: () => { const w = plot.w, m = room(w); return { names: tags, seen: 1 - aside, at: m.l + Math.log(show) / LOG * (w - m.l - m.r), right: w - m.r }; } };
})();
