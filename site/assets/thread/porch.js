/* The gramophone in the list of experiences. At rest it is a picture. A mouse that comes near wakes it: the same machine, drawn live in the very place of its picture, winds itself up, opens its horns
   and plays; when the mouse goes it runs down and closes. Who goes in takes it along: the experience begins with the eye where it was here */
(() => {
  'use strict';
  const room = document.querySelector('.room[data-live]'), calm = matchMedia('(prefers-reduced-motion:reduce)'); if (!room) return;
  const img = room.querySelector('img'), TAU = Math.PI * 2, clamp = (x, a = 0, b = 1) => Math.max(a, Math.min(b, x)), follow = (x, to, dt, w) => to + (x - to) * Math.exp(-w * dt), lin = c => c.map(x => { x /= 255; return x <= .04045 ? x / 12.92 : ((x + .055) / 1.055) ** 2.4; }), mix = (a, b, k) => a.map((x, i) => x + (b[i] - x) * k);
  /* the picture was taken from here (gramophone/still.mjs), twelve by five: so wide that only its sides are ever cut away */
  const EYE = { tx: 0, ty: 0, tz: .05, az: .4, el: .165, d: 2.575, fov: .4, sx: .255, sy: .196, blur: .1, fd: 2.575 }, BUD = .10, WIDE = 2.4;
  const BLUE = lin([46, 82, 255]), GOLD = lin([255, 190, 48]), GREY = [.62, .55, .46];
  /* where the picture lies in its box: it covers all of it, so a part is cut away */
  const lies = () => { const r = img.getBoundingClientRect(), [px, py] = getComputedStyle(img).objectPosition.split(' ').map(v => parseFloat(v) / 100), w = Math.max(img.offsetWidth, img.offsetHeight * WIDE), h = w / WIDE; return { w: img.offsetWidth, h: img.offsetHeight, left: r.left, top: r.top, x: (img.offsetWidth - w) * px, y: (img.offsetHeight - h) * py, iw: w, ih: h }; };
  /* the same eye for another window, W by H, in which that picture lies at x, y */
  const through = (c, W, H, x, y, iw, ih) => ({ ...c, fov: 2 * Math.atan(Math.tan(c.fov / 2) * H / ih), sx: (2 * x + iw - W + c.sx * iw) / W, sy: (H - 2 * y - ih + c.sy * ih) / H });
  let E = null, D, K, asked = null, want = false, live = false, raf = 0, last = 0, el, L = null, late = 0, seen = 0, thrift = 1; const mouse = { x: 0, y: 0, last: 0 };
  const s = { now: 0, wound: 0, crank: .6, crankV: 0, gear: 0, power: 0, x: .02, v: 0, open: [BUD, BUD, BUD], openV: [0, 0, 0], lift: [1, 1, 1], liftV: [0, 0, 0], was: [-1, -1, -1], hits: [0, 0, 0], glow: [0, 0, 0], near: [0, 0, 0], cols: [GREY, GREY, GREY], neck: [0, 0, 0], agree: 0, c: 0, all: false, glass: 0, alive: 0, px: 0, py: 0, rings: [], score: 0 };
  const HERE = [0, 1 / 7, 3 / 7], LINKS = f => document.querySelector(`link[href*="thread/${f}"],link[href*="assets/${f}"]`).href, script = f => new Promise((ok, no) => { const e = document.createElement('script'); e.src = LINKS(f); e.onload = ok; e.onerror = no; document.head.append(e); });
  function fit() { L = lies(); const own = Math.min(3, devicePixelRatio || 1), k = clamp(Math.sqrt((E.points ? E.points[0] : 1.45e6) / Math.max(1, L.w * L.h)), Math.min(E.points ? .45 : .62, own), Math.min(1, own)) * thrift, W = Math.max(2, Math.round(L.w * own)), H = Math.max(2, Math.round(L.h * own)); E.sheets(Math.max(2, Math.round(L.w * k)), Math.max(2, Math.round(L.h * k)), W, H, W, H); }
  async function load() {
    el = document.createElement('canvas'); el.setAttribute('aria-hidden', 'true'); img.parentNode.after(el); /* a card that is lost takes the machine with it, and its picture is still there */ el.addEventListener('webglcontextlost', () => { cancelAnimationFrame(raf); raf = 0; E = null; live = false; el.remove(); });
    await Promise.all(['circle-core.js', 'machine.js', 'prints.js'].map(script)); await script('core.js'); D = window.Disc; E = await window.Gramophone(el); if (!E) return; K = E.K;
    await Promise.race([document.fonts.load('700 40px Schibsted'), new Promise(r => setTimeout(r, 1500))]); E.drawn('deck', 2048, 2048, window.Prints.deck); E.drawn('label', 2048, 2048, (c, w) => window.Prints.label(c, w)); fit();
    new ResizeObserver(() => { if (!E) return; fit(); if (!raf) picture(); }).observe(el);
    /* gathered in silence until it is as fine as the picture that it takes the place of */
    for (let i = 0; i < 20; i++) picture(); wake();
  }
  function step(dt) {
    /* nobody has moved for a while: the spring has run out */ if (want && performance.now() - mouse.last > 3e4) want = false;
    s.now += dt; const on = want ? 1 : 0; s.alive = follow(s.alive, on, dt, want ? 1.6 : 2.4);
    if (want && s.wound < 3) s.crankV = follow(s.crankV, -7.2, dt, 9); else s.crankV *= Math.exp(-2.2 * dt); if (Math.abs(s.crankV) < .02) s.crankV = 0; s.crank += s.crankV * dt; s.wound = want ? Math.min(3, s.wound - s.crankV * dt / 4.2) : Math.max(0, s.wound - 2.4 * dt);
    s.power = follow(s.power, want && s.wound > .9 ? 1 : 0, dt, want ? 2.2 : 1.7); s.v = follow(s.v, s.power * .085 * on, dt, want ? 1.8 : 1.5); if (Math.abs(s.v) < 2e-4 && !want) s.v = 0; s.x += s.v * dt; s.gear += (s.power * .55 * TAU * .35 - s.crankV * .4) * dt * (want || s.v ? 1 : 0);
    for (let j = 0; j < 3; j++) {
      /* one after another, and the one that the mouse is near opens a little more */
      const to = want && s.wound > .5 + .7 * j ? 1 + .13 * s.near[j] : BUD; s.openV[j] += (24 * (to - s.open[j]) - 5.8 * s.openV[j]) * dt; s.open[j] = Math.max(0, s.open[j] + s.openV[j] * dt);
      const down = want && s.open[j] > .72 && s.power > .5; if (!down) { s.liftV[j] += (34 * (1 - s.lift[j]) - 10 * s.liftV[j]) * dt; s.lift[j] = Math.min(1, s.lift[j] + s.liftV[j] * dt); } else if (s.lift[j] > 0) { s.liftV[j] = Math.max(-1.25, s.liftV[j] - 5.5 * dt); if (s.lift[j] < .3) s.liftV[j] = Math.max(s.liftV[j], -.25 - s.lift[j] * 2.4); s.lift[j] = Math.max(0, s.lift[j] + s.liftV[j] * dt); if (!s.lift[j]) s.liftV[j] = 0; }
      const c = s.lift[j] < .05 ? D.col(D.START, HERE[j] - s.x) : -1; if (c >= 0 && s.was[j] >= 0 && c !== s.was[j]) s.hits[j] = 1; s.hits[j] *= Math.exp(-3.2 * dt); s.was[j] = c; s.cols[j] = mix(s.cols[j], c < 0 ? GREY : c ? GOLD : BLUE, 1 - Math.exp(-(c < 0 ? 5 : 14) * dt));
      const d = L && want ? (() => { const p = E.project(E.ring(K.A0 + HERE[j], 1.93, 1.27)); return Math.hypot(p[0] * L.w - mouse.x, p[1] * L.h - mouse.y) / L.ih; })() : 9; s.near[j] = follow(s.near[j], want ? Math.exp(-((d / .15) ** 2)) : 0, dt, 6);
    }
    const a = s.was[0] >= 0 && s.was[0] === s.was[1] && s.was[1] === s.was[2]; if (a) s.c = s.was[0]; if (a && !s.all) { s.rings.push({ t: s.now, c: s.c }); if (s.rings.length > 4) s.rings.shift(); } s.all = a; s.agree = follow(s.agree, a ? 1 : 0, dt, a ? 9 : 4.5);
    for (let j = 0; j < 3; j++) s.glow[j] = follow(s.glow[j], s.power * (s.lift[j] < .05 ? 1.05 + .45 * s.agree + .7 * s.hits[j] : .16 + .3 * clamp(Math.abs(s.openV[j]) * .5)), dt, 9);
    s.neck = s.neck.map((v, i) => follow(v, s.power * ([1, .78, .50][i] * .40 * (1 - s.agree) + s.cols[0][i] * .9 * s.agree), dt, 6)); s.glass = follow(s.glass, s.power > .5 ? 1 : 0, dt, 2.8); s.px = follow(s.px, want ? mouse.x / L.w - .5 : 0, dt, 2.2); s.py = follow(s.py, want ? mouse.y / L.h - .5 : 0, dt, 2.2);
  }
  const eye = () => ({ ...EYE, az: EYE.az + .10 * s.px + s.alive * .010 * Math.sin(s.now * .23), el: EYE.el + .035 * s.py + s.alive * .006 * Math.sin(s.now * .19) });
  function picture() {
    const c = through(eye(), L.w, L.h, L.x, L.y, L.iw, L.ih), lp = [], lc = [], here = HERE.map(h => K.A0 + h), light = (p, col, k) => { lp.push(...p); lc.push(...col.map(v => v * k)); }, waves = new Array(16).fill(1), swell = new Array(16).fill(1), P = D.START;
    here.forEach((a, j) => light(E.ring(a, 1.95, 1.25), s.cols[j], s.glow[j] * clamp(s.open[j]) * 1.6)); here.forEach((a, j) => light(E.ring(a, .9, .2), s.cols[j], s.glow[j] * .5 * (1 - s.lift[j]))); const m = .35 + .65 * s.power; light([.12, -1.70, -.24], [3, 1.9, .9], m);
    const beads = Array.from({ length: 7 }, (_, i) => { const p = E.ring(.5 + (3 - i) * K.CELL, 1.863, .050); light([p[0], p[1], p[2] + .05], GREY, 0); return { p, k: 1, c: GREY, lit: .05 }; }); s.rings.forEach((r, i) => { waves[i * 4] = Math.min(1, (s.now - r.t) / 1.5); swell[i * 4] = Math.min(1, (s.now - r.t) / 4.5); waves[i * 4 + 1] = swell[i * 4 + 1] = r.c; });
    E.line.n = E.edge.n = 0; const dir = [Math.sin(c.az) * Math.cos(c.el), -Math.cos(c.az) * Math.cos(c.el), Math.sin(c.el)], far = Math.exp(c.d);
    E.frame({ eye: [c.tx + dir[0] * far, c.ty + dir[1] * far, c.tz + dir[2] * far], target: [c.tx, c.ty, c.tz], fov: c.fov, shift: [c.sx, c.sy], focus: Math.exp(c.fd), blur: c.blur, days: [1, 0, 0], key: 0, keyK: 1, dim: 1, envA: 0, envB: 1, envT: 0, spin: ((s.x + K.A0) % 1 + 1) % 1, crank: s.crank, gear: s.gear,
      needles: here.map((a, j) => ({ a, lift: s.lift[j], fold: 0, open: s.open[j], lit: s.glow[j], c: s.cols[j], ring: s.hits[j] * .55 + s.agree * .25 + .5 * Math.min(1, Math.abs(s.openV[j]) * .15), run: s.now * 30, hot: .7 * s.near[j] })), sliders: [.5, .5, .5], hotCap: -1, beads, marks: [], flow: null, cuts: [P.cuts, P.c], glass: [s.glass, ((s.x % 1) + 1) % 1, 0, 0], legs: HERE, rowK: s.lift.map(l => 1 - clamp(l / .35)),
      when: [1, 0, 0], swell, brush: null, neck: s.neck, tones: [BLUE, GOLD], play: s.power, still: 0, quiet: [2, 2, 3, 3], time: s.now, blue: BLUE, gold: GOLD, glow: .28, waves, lampP: lp, lampC: lc, lamps: 7, bloom: .045, expo: 1.18, vig: .8, part: L.h / L.ih });
  }
  /* it stops by itself when everything lies as in the picture again */
  const settled = () => !want && s.alive < .002 && !s.v && !s.crankV && s.power < .004 && s.open.every((o, j) => Math.abs(o - BUD) < .002 && Math.abs(s.openV[j]) < .002) && s.lift.every(l => l > .998) && Math.abs(s.px) + Math.abs(s.py) < .001 && s.rings.every(r => s.now - r.t > 4.6);
  function tick(t) {
    raf = 0; const raw = last ? (t - last) / 1000 : 1 / 60; last = t; const dt = clamp(raw, .001, .05); if (E.G) { const k = E.G.ease(thrift); if (k !== thrift) { thrift = k; fit(); } } else if (raw < .2 && ++seen > 20) { late = follow(late || raw, raw, 1, .05); if (late > .024 && seen > 90 && thrift > .5) { thrift = Math.max(.5, thrift * .8); seen = 0; late = 0; fit(); } }
    step(dt); if (!E.G || E.G.free()) picture(); if (!live) { live = true; el.setAttribute('data-on', ''); } if (!settled() && !document.hidden) raf = requestAnimationFrame(tick); else last = 0;
  }
  function wake() { if (E && !raf && (want || live)) { last = 0; raf = requestAnimationFrame(tick); } }
  const get = () => { if (!calm.matches) asked ||= load().catch(e => { console.error(e); }); };
  /* the first move of a mouse anywhere on the page is reason enough to fetch it */
  addEventListener('pointermove', e => { if (e.pointerType === 'mouse') get(); }, { once: true, passive: true });
  const at = e => { const r = room.getBoundingClientRect(); mouse.x = e.clientX - r.left; mouse.y = e.clientY - r.top; }, begin = () => { if (calm.matches) return; want = true; mouse.last = performance.now(); get(); wake(); }, end = () => { want = false; wake(); };
  room.addEventListener('pointermove', e => { if (e.pointerType !== 'mouse') return; at(e); mouse.last = performance.now(); if (!want) begin(); }, { passive: true }); room.addEventListener('pointerleave', () => { if (!room.matches(':focus-visible')) end(); }); room.addEventListener('focus', () => { if (room.matches(':focus-visible')) { const r = lies(); mouse.x = r.w * .7; mouse.y = r.h * .4; begin(); } }); room.addEventListener('blur', () => { if (!room.matches(':hover')) end(); });
  document.addEventListener('visibilitychange', () => { if (!document.hidden) wake(); }); addEventListener('pageshow', e => { if (e.persisted) { want = false; wake(); } });
  /* going in: where the eye is, how the machine stands, and the last picture of it, which the next page shows until it can draw its own */
  room.addEventListener('click', e => {
    if (e.metaKey || e.ctrlKey || e.shiftKey || e.altKey || calm.matches) return; const l = lies(); /* on a narrow window the machine stands above the words, and the experience begins by itself */ if (l.h < innerHeight * .8) return; const o = { at: Date.now(), eye: through(E && live ? eye() : EYE, innerWidth, innerHeight, l.left + l.x, l.top + l.y, l.iw, l.ih), box: [l.left, l.top, l.w, l.h] };
    if (E && live) { picture(); o.shot = el.toDataURL('image/jpeg', .86); Object.assign(o, { open: s.open, lift: s.lift, x: s.x, v: s.v, crank: s.crank, cols: s.cols, glow: s.glow }); } else { o.shot = img.currentSrc || img.src; o.box = [l.left + l.x, l.top + l.y, l.iw, l.ih]; o.open = matchMedia('(hover:none)').matches ? [1, 1, 1] : [BUD, BUD, BUD]; }
    try { sessionStorage.setItem('porch', JSON.stringify(o)); } catch { /* no room for the picture: it begins as for anybody else */ }
  });
  window.__porch = { s, get E() { return E; }, begin, end, step, picture, fit, settled, get live() { return live; }, get L() { return L; }, mouse };
})();
