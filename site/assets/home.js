(function () {
  'use strict';
  const $ = s => document.querySelector(s), $$ = s => [...document.querySelectorAll(s)], { clamp, ease, mix, follow } = Flat, { turn, thread, swing, spot, quint } = Stage;
  const N = 24, fmt = x => x.toLocaleString('en-US'), name = t => t.map(v => v + 1).join('–'), calm = Shell.calm, { count, words } = Shell;

  /* ---- the story: the scroll chooses the scene, and the drawing goes there ---- */
  const SCENES = ['hero', 'rule', 'chaos', 'chaos2', 'fan', 'sweep', 'grow'], FILL = [.07, .07, .07, .07, .86, .3, .86], TINT = ['analysis', 'number', 'analysis', 'combinatorics', 'graph', 'number', 'algebra'];
  const still = i => i / N, FAN = Stage.fan(N), RULE = [{ id: 'x1', v: [0, 6, 15], way: [0, 6, 15], c: 0, fill: .82 }, { id: 'x2', v: [0, 9, 18], way: [0, 9, 18], c: 1, fill: .82 }], CLASH = S3.clash(RULE[0].v, RULE[1].v);
  let seed = 44, chaos = [], before = [], loom = null, q = 0, pace = 0, goal = 0, want = N, scene = 0, sweeping = 0; const size = { x: N, v: 0 };

  /* Precompute clean ordering metadata for the 3-wave fan architectural reveal (gold fan -> blue rays -> crimson rim) */
  const FAN_META = FAN.tris.map(f => {
    if (f.c === 1) { /* Gold: Point 1 joined to each consecutive pair (0, i, i+1), sweep clockwise 1..21 */
      const idx = (f.v[1] - 1) / Math.max(1, N - 3);
      return { ...f, order: idx };
    }
    if (f.c === 0) { /* Blue: Side 1-2 joined to every other point (0, 1, k), cascade symmetrically outward from bottom k=12 */
      const k = f.v[2], dist = Math.abs(k - 12.5) / 10.5;
      return { ...f, way: [0, 1, k], order: dist };
    }
    /* Red: Three points in a row (i, i+1, i+2), zip smoothly clockwise around the rim */
    const idx = f.v[0] / Math.max(1, N - 3);
    return { ...f, way: [f.v[0], f.v[1], f.v[2]], order: idx };
  });

  /* where two sides cross */
  const meet = h => { const [a, b, c, d] = [...h.p, ...h.q].map(i => Flat.on(0, 0, i / N, 1)), D = (b[0] - a[0]) * (d[1] - c[1]) - (b[1] - a[1]) * (d[0] - c[0]), k = ((c[0] - a[0]) * (d[1] - c[1]) - (c[1] - a[1]) * (d[0] - c[0])) / D; return [mix(a[0], b[0], k), mix(a[1], b[1], k)]; };

  /* a full circle in random order. Two neighbours never share most of their triangles, so that each point shows its own. */
  function reseed() {
    let F; const deg = v => F.filter(t => t.includes(v)).length; do F = S3.randomFull(N, ++seed); while (Array.from({ length: N }, (_, v) => v).some(v => { const u = (v + 1) % N, a = Math.min(deg(v), deg(u)); return a < 7 || F.filter(t => t.includes(v) && t.includes(u)).length > .62 * a; }));
    const L = F.map(v => {
      const g = Math.min(v[1] - v[0], v[2] - v[1], N - v[2] + v[0]);
      /* angular centroid around rim for clean radial dissolve waves */
      const ang = ((v[0] + v[1] + v[2]) / 3) / N;
      return { id: 'R' + S3.key(v), v, c: g === 1 ? 0 : g < 4 ? 1 : 2, a: v.map(still), ang };
    });
    before = loom ? chaos.map(x => ({ ...x, id: 'o' + x.id, k0: quint(woven(x)) })).filter(x => x.k0 > .01) : [];
    chaos = L; loom = weave(chaos);
  }
  /* one thread weaves the whole circle: the first triangles slowly and clearly, chord-by-chord; then a brief clash demo that stops cleanly
     at the crossing chord and recoils; then an accelerating spiral cascade ending in a rim-wide harmonic ripple */
  function weave(L) {
    const left = new Set(L), by = new Map(), done = [], hits = [], tone = []; let at = 0, t = before.length ? .34 : .12, stop = null;
    const deg = v => { let k = 0; for (const x of left) if (x.v.includes(v)) k++; return k; }, wide = v => Math.min(v[1] - v[0], v[2] - v[1], N - v[2] + v[0]);
    while (left.size) {
      const i = done.length;
      if (i === 4) {
        let best = null; for (const v of S3.triples(N)) if (v.includes(at) && wide(v) > 4) { const h = S3.blocker(v, done.map(x => x.v)); if (!h || h.r !== at) continue; const o = h.p.every(p => v.includes(p)) ? [h.p, h.q] : [h.q, h.p], x = meet(h), far = Math.min(...o[0].map(p => Math.hypot(spot(p / N)[0] - x[0], spot(p / N)[1] - x[1]))); if (!best || far > best.far) best = { far, x, side: o[1], from: at, by: o[0][0] }; }
        if (best) { stop = { ...best, t: t + .1 }; t += 1.05; }
      }
      let next = null, score = -1e9; for (const x of left) { const has = x.v.includes(at), near = has ? 0 : Math.min(...x.v.map(v => Math.abs(turn(at / N, v / N)))), s = (has ? 100 : -100 * near) + (i < 14 ? Math.min(6, wide(x.v)) - (tone[0] === x.c ? 5 : 0) - (tone[1] === x.c ? 2 : 0) : 0) + (i * 7 + x.v[1] * 5) % 3; if (s > score) { score = s; next = x; } }
      left.delete(next); tone.unshift(next.c); const a = next.v.includes(at) ? at : next.v.reduce((b, v) => Math.abs(turn(at / N, v / N)) < Math.abs(turn(at / N, b / N)) ? v : b), [b, c] = next.v.filter(v => v !== a).sort((p, q) => deg(p) - deg(q));
      const slow = Math.exp(-i / 5.5), d = .28 + .28 * slow; by.set(next.id, { t, d, n: i, way: [a, b, c] });
      hits.push([t + d * .33, b, i], [t + d * .66, c, i]); done.push(next); at = c; t += .013 + .34 * slow;
    }
    hits.sort((p, q) => p[0] - q[0]); const end = Math.max(...[...by.values()].map(x => x.t + x.d)); return { by, stop, hits, order: done, t: calm.matches ? end + 9 : 0, end, last: at, hit: 0, landed: -1 };
  }
  const RETURN = 1.02, total = $$('[data-chaos]');
  /* the time of the loom goes on: points swing gently when the thread touches them, and the number counts the triangles that are there */
  function spin(dt) {
    const o = loom; if (calm.matches && !o.full) { o.t = o.end + 9; o.full = true; before = []; } if (o.t <= o.end + .9) { o.t += dt; for (; o.hit < o.hits.length && o.hits[o.hit][0] <= o.t; o.hit++) stage.pluck(o.hits[o.hit][1], 3.5 + 7.5 * Math.exp(-o.hits[o.hit][2] / 8)); if (o.t >= o.end && !o.full) { o.full = true; before = []; stage.ripple(o.last); } }
    let k = 0; for (const x of o.order) { const y = o.by.get(x.id); if (y.t + y.d <= o.t) k++; } if (k !== o.landed) { o.landed = k; total.forEach(e => e.textContent = k); } return o.t < o.end + .9;
  }
  const woven = x => { const y = loom.by.get(x.id); return clamp((loom.t - y.t) / y.d); };
  /* silky, unhurried critically-damped travel between scenes: zero overshoot, keeps momentum cleanly on fast scroll */
  function travel(dt) {
    if (calm.matches) { q = goal; pace = 0; return; } if (q === scene && stage.dim > .04) return;
    const W = 4.6, x = q - goal, a = (pace + W * x) * dt, e = Math.exp(-W * dt), to = (x + a) * e;
    if (Math.abs(to) < .0045 && Math.abs(pace) < .12 || to * x < 0) { const was = q; q = goal; pace = 0; if (goal === 4 && was < 4) stage.ripple(0); } else { q = goal + to; pace = (pace - W * a) * e; }
  }
  /* the drawing answers to the pointer when it is all there */
  function model(t, dt) { const m = shape(t, dt); m.rests = q === goal && (q > 3 || loom.t >= loom.end); stage.part = SCENES[scene] === 'fan' ? wish : -1; return m; }
  let wish = -1;
  function shape(t, dt) {
    travel(dt); let busy = spin(dt * (loom.asked ? 1.15 : q > 1.3 ? 1 + 4 * clamp(q - 1.3) : 1)); if (q !== goal) busy = true; if (Flat.glide(size, want, dt, 24, .004) && q > 5) busy = true;
    const now = Math.round(q); if (now !== scene) enter(now);
    const k = Math.min(5, Math.floor(q)), e = q - k, fill = mix(FILL[k], FILL[k + 1], ease(e));
    if (k > 3) { const F = q <= 5 ? FAN : Stage.fan(mix(N, size.x, ease(e))); return { ...F, fill, busy }; }

    /* ---- Transition 3 <-> 4 (chaos2 <-> fan): clean mist dissolve of chaos, then 3 architectural waves (Gold Fan -> Blue Crown -> Crimson Rim) ---- */
    if (k === 3) {
      const tris = [];
      /* Act 1 (e in 0..0.34): chaos dissolves smoothly away in a gentle angular wave, clearing the circle completely */
      if (e < .36) {
        chaos.forEach(x => {
          const s = woven(x); if (s <= .01) return;
          const fade = 1 - quint(clamp((e - .12 * (1 - x.ang)) / .22));
          if (fade > .01) tris.push({ ...x, k: quint(s) * fade, fill: FILL[3] });
        });
      }
      /* Act 2 (e in 0.28..1.0): 3 unmistakable architectural waves that teach the proof visually */
      if (e > .26) {
        for (const f of FAN_META) {
          if (f.c === 1) {
            /* Wave 1 — Golden Fan: 21 wedges sweep open sequentially clockwise around Point 1 like a folding fan */
            const w = quint(clamp((e - .28 - f.order * .22) / .14));
            if (w <= .01) continue;
            const a2 = mix(still(f.v[1]), still(f.v[2]), w);
            tris.push({ id: f.id, v: f.v, c: 1, fill: .86, k: Math.min(1, w * 1.4), a: [still(f.v[0]), still(f.v[1]), a2] });
          } else if (f.c === 0) {
            /* Wave 2 — Blue Ray Crown: 22 triangles cascade symmetrically from bottom outward */
            const u = quint(clamp((e - .50 - f.order * .18) / .16));
            if (u <= .01) continue;
            tris.push({ id: f.id, v: f.v, way: f.way, c: 0, fill: .86, k: 1, u });
          } else {
            /* Wave 3 — Crimson Rim: 21 rim slivers zip cleanly clockwise around the circumference */
            const u = quint(clamp((e - .72 - f.order * .16) / .12));
            if (u <= .01) continue;
            tris.push({ id: f.id, v: f.v, way: f.way, c: 2, fill: .86, k: 1, u });
          }
        }
      }
      return { pos: still, count: N, n: N, fill: .86, tris, busy };
    }

    /* ---- Scenes 0, 1, 2 (hero <-> rule <-> chaos): 3-act choreography with smooth 24->8 pearl condensation (ZERO caterpillar clumps!) ---- */
    const r = k === 0 ? e : k === 1 ? 1 - e : 0;
    const g = quint(clamp((r - .26) / .28));
    /* Non-cardinal points glide slightly toward their cardinal neighbour while smoothly shrinking & fading to zero */
    const pos = v => (v + (v % 3 === 1 ? -.45 * g : v % 3 === 2 ? .45 * g : 0)) / N;
    const dotAlpha = v => v % 3 === 0 ? 1 : 1 - g;
    const dotScale = v => v % 3 === 0 ? 1 : 1 - .85 * g;
    const tris = [];

    /* Old circle dissolves cleanly on reseed (never jagged retracting laser threads) */
    if (before.length && r < .1) {
      const fadeOld = 1 - quint(clamp(loom.t / .30));
      if (fadeOld > .01) for (const x of before) tris.push({ ...x, k: x.k0 * fadeOld });
    }

    /* Chaos triangles: cleanly woven on hero/chaos, cleanly dissolved by r = 0.34 before 24 -> 8 condensation begins */
    if (r < .36) {
      chaos.forEach(x => {
        const s = woven(x); if (!s) return;
        const y = loom.by.get(x.id), i = y.n, young = s < 1 || loom.t - y.t - y.d < .6;
        const fade = r > 0 ? 1 - quint(clamp((r - .12 * x.ang) / .22)) : 1;
        if (fade <= .01) return;
        const glow = young ? (s < 1 ? .42 * clamp(s * 3) : .38 * (1 - (loom.t - y.t - y.d) / .6) ** 2) : 0;
        if (young) busy = true;
        if (s >= 1) {
          tris.push(young || fade < 1 ? { ...x, k: fade, glow } : x);
        } else {
          tris.push({ ...x, way: y.way, k: fade, u: swing(s), glow, stylus: i < 6 && r === 0 });
        }
      });
    }

    /* Refined clash demo during hero weave: traces smoothly out, strikes the blocking chord with a crimson ring, then recoils cleanly */
    let stop = null; const S = loom.stop, T = S ? loom.t - S.t : -1;
    if (S && T > 0 && T < RETURN && k < 3 && !r) {
      const go = T < .38 ? quint(T / .38) : T < .72 ? 1 : 1 - quint((T - .72) / .30);
      const way = [spot(S.from / N), spot(S.by / N), S.x], p = thread(way, go), bent = p[1] !== p[2];
      const hitK = T < .38 ? 0 : T < .72 ? Flat.out((T - .38) / .18) : 1 - quint((T - .72) / .20);
      const alpha = T < .08 ? T / .08 : T > .88 ? clamp((RETURN - T) / .14) : 1;
      stop = { p: bent ? p : [p[0], p[2]], s: S.side, k: hitK, pulse: clamp((T - .38) / .52), alpha };
    }

    /* Act 3 of hero -> rule (r in 0.50..1.0): Blue triangle traces cleanly, then Gold triangle traces cleanly, THEN clash ignites! */
    if (r > .48) {
      RULE.forEach((x, i) => {
        const u = quint(clamp((r - .50 - i * .14) / .24));
        if (u > .005) tris.push({ ...x, k: 1, u, stylus: u < .84 && r < .98 });
      });
    }
    return { pos, dotAlpha, dotScale, count: N, n: mix(N, 8, g), step: r === 1 ? 3 : 1, fill, tris, busy, stop, clash: r > .84 ? [CLASH, quint(clamp((r - .84) / .16))] : null };
  }
  const legend = $$('.legend button'), drop = () => { sweeping++; stage.marks = []; stage.trace = []; $('#bar').style.transform = 'scaleX(0)'; };
  const stage = new Stage($('#stage'), { glass: true, touch: true, model }), pins = new Pins(stage, $('#pins'), pick), have = new Set(FAN.tris.map(f => S3.key(f.v))), F24 = FAN.tris.map(f => f.v);
  stage.test = t => have.has(S3.key(t)) ? { has: true } : { hit: S3.blocker(t, F24) };
  function enter(s) { scene = s; drop(); point(legend.findIndex(b => b.matches(':focus-visible'))); stage.peek(-1); stage.pick([]); pins.set(SCENES[s] === 'sweep' ? N : 0); pins.mark([]); words($('#say')); $('.story').style.setProperty('--t', `var(--${TINT[s]})`); }

  /* a scene gives way when the scroll is 6 tenths of the way to the next one, in either direction. Between 4 and 6 tenths nothing
     changes, so that small touches around the border do not start anything. What starts is always finished. */
  const steps = $$('.step'); let tops = [];
  const measure = () => { tops = steps.map(e => e.getBoundingClientRect().top + scrollY); look(); };
  /* a page that opens in the middle, after a reload or on the way back, opens as it would be if one had read down to there: nothing of what is above is played.
     The browser puts the page in its place some time after the start, and before anybody has touched it */
  let arriving = true; const settled = () => { arriving = false; }; for (const k of ['wheel', 'touchstart', 'pointerdown', 'keydown']) addEventListener(k, settled, { passive: true, once: true }); addEventListener('load', () => setTimeout(settled, 250), { once: true });
  function arrive() { const o = loom, s = $('.story'); q = goal; pace = 0; o.t = o.end + 9; o.full = true; o.hit = o.hits.length; before = []; s.style.transition = 'none'; enter(goal); s.offsetWidth; s.style.transition = ''; }
  function look() { const y = scrollY; let i = 0; while (i < tops.length - 1 && y >= tops[i + 1]) i++; const f = i < tops.length - 1 ? clamp((y - tops[i]) / (tops[i + 1] - tops[i])) : 0; const at = i + f; while (at > goal + .6) goal++; while (at < goal - .6) goal--; if (goal !== q) { if (arriving) arrive(); stage.kick(); } }
  addEventListener('scroll', look, { passive: true }); new ResizeObserver(measure).observe($('.steps')); addEventListener('resize', measure);
  $('#again').onclick = () => { reseed(); loom.asked = true; stage.kick(); };
  /* pointing at a line of the legend shows only its triangles */
  function point(i) { wish = i; legend.forEach((b, k) => b.classList.toggle('on', k === i)); stage.kick(); }
  legend.forEach((b, i) => { let finger = false; b.onpointerdown = e => { finger = e.pointerType === 'touch'; }; b.onpointermove = e => { if (e.pointerType !== 'touch' && wish !== i && Flat.moved()) point(i); }; b.onfocus = () => { if (b.matches(':focus-visible')) point(i); }; b.onclick = () => point(finger && wish === i ? -1 : i); b.onpointerleave = e => { if (e.pointerType !== 'touch') point(-1); }; b.onblur = () => point(-1); });

  /* pick three points on the full circle */
  function pick(i) {
    drop(); let sel = stage.sel.length === 3 ? [] : stage.sel; if (stage.sel.length === 3) stage.pick([]);
    sel = sel.includes(i) ? sel.filter(v => v !== i) : [...sel, i]; pins.mark(sel); stage.pick(sel);
    if (sel.length < 3) { words($('#say'), sel.length === 1 ? 'Pick two more points.' : sel.length ? 'Pick one more point.' : ''); return; }
    const t = [...sel].sort((a, b) => a - b), { has, hit } = stage.test(t);
    if (has) words($('#say'), 'Triangle {0} is already there. Try another.', name(t)); else words($('#say'), 'Triangles {0} and {1} clash: they share point {2} and the opposite sides cross.', name(t), name(hit.s), hit.r + 1);
  }
  /* every missing triangle is tried, and leaves a red dot where it crosses one that is there: the first ones slowly enough to be seen */
  $('#sweep').onclick = () => {
    const miss = S3.triples(N).filter(t => !have.has(S3.key(t))), seen = new Set(); drop(); stage.pick([]); pins.mark([]);
    const me = sweeping, T = calm.matches ? 0 : 3800, t0 = performance.now(); let done = 0, fit = 0, shownAt = -1; words($('#say'));
    (function run(now) {
      if (sweeping !== me || SCENES[scene] !== 'sweep') return;
      const upto = T ? Math.min(miss.length, Math.ceil(miss.length * clamp((now - t0) / T) ** 2.4)) : miss.length;
      for (; done < upto; done++) { const hit = S3.blocker(miss[done], F24); /* untested: the theorem says that nothing fits */ if (!hit) { fit++; continue; } const k = [...hit.p, ...hit.q].join(); if (!seen.has(k)) { seen.add(k); stage.marks.push(meet(hit)); } }
      if (T && done < miss.length && done !== shownAt) { shownAt = done; stage.trace.push({ v: miss[Math.max(0, done - 1)], k: 1 }); } stage.kick(); $('#bar').style.transform = `scaleX(${done / miss.length})`;
      if (done < miss.length) requestAnimationFrame(run); else words($('#say'), '{0} tested. {1} fit. Each red dot is a crossing that stopped one. This checks 24 points; the proof covers every number of points.', fmt(done), fit);
    })(t0);
  };
  /* True linear Desmos-grade coordinate plot: n in [5, 72] (matching slider 1:1), y in [0, 4] triangles per point */
  const LX = n => 32 + (n - 5) / 67 * 400, LY = v => 168 - v * 38;
  {
    let d1 = '', d2 = '';
    for (let i = 0; i <= 134; i++) {
      const n = 5 + i * .5, x = LX(n).toFixed(1);
      d1 += (i ? 'L' : 'M') + x + ' ' + LY(3 - 8 / n).toFixed(1);
      d2 += (i ? 'L' : 'M') + x + ' ' + LY(.6 * Math.log2(n)).toFixed(1);
    }
    $('#curve').setAttribute('d', d1);
    $('#want').setAttribute('d', d2);
  }
  $('#n').oninput = e => {
    const n = want = +e.target.value, x = LX(n), y1 = LY(3 - 8 / n), y2 = LY(.6 * Math.log2(n));
    $('#rn').textContent = n; $('#rt').textContent = 3 * n - 8; $('#rp').textContent = ((3 * n - 8) / n).toFixed(2);
    $('#here').setAttribute('transform', `translate(${x.toFixed(1)} ${y1.toFixed(1)})`);
    $('#here2').setAttribute('transform', `translate(${x.toFixed(1)} ${y2.toFixed(1)})`);
    const drop = $('#drop'); drop.setAttribute('x1', x.toFixed(1)); drop.setAttribute('x2', x.toFixed(1)); drop.setAttribute('y1', Math.min(y1, y2).toFixed(1));
    stage.kick();
  };
  $('#n').oninput({ target: $('#n') });

  /* ---- game ---- */
  let n = 6, shown = 6, full = false, H = [], hint = false, uid = 0; const T = [], G = new Map(), bn = { x: 6, v: 0 };
  const board = new Stage($('#board'), { labels: true, rim: .8, model: (t, dt) => {
    let busy = Flat.glide(bn, n, dt, 7.5, .004); const pos = i => Math.min(1, i / bn.x), there = Math.ceil(bn.x - 1e-6); /* a new point comes out of the first one, and swings */ if (there < shown) shown = there; else if (there > shown && board.sz[shown]) board.pluck(shown++, 9);
    for (let i = T.length - 1; i >= 0; i--) { const q = T[i]; if (q.wait > 0) { q.wait -= dt; busy = true; } else if (q.u !== q.to) { q.u = calm.matches ? q.to : clamp(q.u + Math.sign(q.to - q.u) * dt / (q.to ? .44 : .26)); busy = true; if (q.u === 1) for (const v of q.v) board.pluck(v, 8); } if (q.glow) { q.glow = follow(q.glow, 0, dt, 8, .02); busy = true; } if (!q.to && !q.u) T.splice(i, 1); }
    if (full && T.every(q => q.u === 1)) { full = false; board.ripple(T.length ? T[T.length - 1].v[2] : 0); } for (const [k, x] of G) { const to = x.keep ? 1 : 0; if (x.k !== to) { x.k = follow(x.k, to, dt, 12, .01); busy = true; } if (!x.k && !to) G.delete(k); }
    return { pos, count: there, n: bn.x, fill: .26, busy, ghosts: [...G.values()], tris: T.map(q => { if (q.u === 1) return { ...q, k: 1, a: q.v.map(pos) }; if (!q.to) return { ...q, k: quint(q.u), a: q.v.map(pos) }; return { ...q, k: 1, u: swing(q.u), stylus: q.u < .84 }; }) };
  } }), bp = new Pins(board, $('#bpins'), place);
  board.test = t => H.some(h => S3.key(h.v) === S3.key(t)) ? { has: true } : { hit: S3.blocker(t, H.map(h => h.v)) };
  const store = Shell.store, best = () => +store.get('s3-best-' + n) || 0, mini = () => S3_MINIMA.find(m => m.n === n);
  for (const m of S3_MINIMA) if (m.n >= 5 && m.n <= 10) { const b = document.createElement('button'); b.type = 'button'; b.textContent = m.n; b.dataset.n = m.n; b.setAttribute('aria-label', m.n + ' points'); b.onclick = () => start(m.n); $('#sizes').append(b); }
  const reset = () => { board.pick([]); bp.mark([]); };
  function start(k) { n = k; H = []; reset(); bp.set(n); Shell.press($('#sizes'), $(`#sizes [data-n="${n}"]`)); $$('#mins th[data-n]').forEach(e => e.classList.toggle('cur', +e.dataset.n === n)); Shell.slide($('#cols')); paint(['Fill {0} points. The proof does it with {1}.', n, 3 * n - 8]); }
  /* what is drawn follows the list H: new triangles trace cleanly chord-by-chord, removed ones dissolve softly */
  function paint(msg, landed) {
    const by = new Map(T.map(q => [q.id, q])), fresh = H.filter(h => !by.has(h.id)), gone = T.filter(q => q.to && !H.some(h => h.id === q.id)); gone.reverse().forEach((q, i) => { q.to = 0; q.wait = calm.matches || !q.u ? 0 : i * .03; });
    { const left = [...fresh]; let at = 0, wait = 0; while (left.length) { const h = left.splice(Math.max(0, left.findIndex(h => h.v.includes(at))), 1)[0], s = Math.max(0, h.v.indexOf(at)), way = h.way || [h.v[s], h.v[(s + 1) % 3], h.v[(s + 2) % 3]]; T.push({ ...h, way, u: landed ? 1 : 0, to: 1, wait: calm.matches ? 0 : wait, glow: landed ? .75 : 0 }); at = way[2]; wait += .07 + .22 * Math.exp(-(fresh.length - left.length) / 5); } }
    const f = S3.fits(n, H.map(h => h.v)), left = new Set(hint ? f.map(S3.key) : []); for (const [k, x] of G) x.keep = left.has(k); if (hint) for (const v of f) if (!G.has(S3.key(v))) G.set(S3.key(v), { v, k: 0, keep: true }); if (fresh.length) full = !f.length; else if (f.length) full = false; board.kick();
    count($('#gt'), H.length); count($('#gf'), f.length); $('#undo').disabled = $('#clear').disabled = !H.length;
    if (!f.length && !(H.demo && msg && msg.length)) {
      const k = H.length, m = mini().min; if (!H.demo && (!best() || k < best())) store.set('s3-best-' + n, k);
      msg = ['Full with {0}. ' + (k !== m ? 'The fewest possible is {1}.' : m < 3 * n - 8 ? 'That is the fewest possible, and it beats the {2} of the proof.' : 'That is the fewest possible.'), k, m, 3 * n - 8];
    }
    $('#gb').textContent = best() || '–'; if (msg) words($('#gsay'), ...msg);
  }
  function place(i) {
    let sel = board.sel; if (sel.length === 3) { board.pick([]); sel = []; }
    sel = sel.includes(i) ? sel.filter(v => v !== i) : [...sel, i]; bp.mark(sel); board.pick(sel); if (sel.length < 3) return;
    const t = [...sel].sort((a, b) => a - b), { has, hit } = board.test(t);
    if (has) { reset(); words($('#gsay'), 'Triangle {0} is already placed.', name(t)); return; }
    if (hit) { words($('#gsay'), 'Triangles {0} and {1} clash: they share point {2} and the opposite sides cross.', name(t), name(hit.s), hit.r + 1); return; }
    /* a pointer has already drawn it; a finger has not */
    const landed = board.hover === i && board.ends.length === 3; H = keep([...H, { id: 'g' + uid++, v: t, way: [...sel], c: H.length % 3 }]); reset(); paint([], landed);
  }
  /* a family that started from the shown answer never counts as the player's best */
  const keep = L => { L.demo = H.demo && L.length > 0; return L; };
  $('#undo').onclick = () => { reset(); H = keep(H.slice(0, -1)); paint([]); };
  $('#clear').onclick = () => { reset(); H = []; paint([]); };
  $('#hint').onclick = e => { hint = !hint; e.target.setAttribute('aria-pressed', hint); paint(); };
  $('#show').onclick = () => { reset(); H = mini().family.map((v, i) => ({ id: 'g' + uid++, v, c: i % 3 })); H.demo = true; paint(['A full circle with {0} triangles, the fewest possible for {1} points.', mini().min, n]); };

  /* the names of the rows are in the page; one column for each circle. What the proof has to spare is a difference, never written down */
  { const rows = [m => m.n, m => 3 * m.n - 8, m => m.min, m => 3 * m.n - 8 - m.min || '–'];
    $$('#mins tr').forEach((r, k) => { for (const m of S3_MINIMA) { const c = document.createElement(k ? 'td' : 'th'); if (!k) c.scope = 'col'; c.dataset.n = m.n; c.translate = false; c.textContent = rows[k](m); if (k === 3 && c.textContent !== '–') c.className = 'less'; r.append(c); } }); }

  Shell.tray($('#sizes')); Shell.tray($('#cols'), 'th[data-n]', '.cur'); reseed(); enter(0); measure(); q = goal; start(6);
  window.__home = { stage, board, S3, get q() { return q; }, get goal() { return goal; }, get woven() { return loom.t > loom.end + .9; } };
})();
