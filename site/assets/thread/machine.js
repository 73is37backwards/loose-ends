/* What the gramophone is, apart from how it is drawn: its measures, where each piece stands, the points of its shapes, and when a new picture would be the same as the last.
   Two engines draw it: scene.js, on the core for WebGPU (assets/gpu/), and engine.js, on WebGL, for who has no WebGPU. Only one of them is ever asked for.
   One unit is the radius of the record; z is up and the deck is at 0; the front looks to -y. Angles are in turns, clockwise from the far side. */
(function () {
  'use strict';
  const TAU = Math.PI * 2, A0 = -3 / 14, RAIL = 1.26, READ = .885, PIVOT = .345, TOP = .1262, SLOT = 1.597, SPANS = [.0165, .0165, .0468], MIDS = [.66175, .72225, .308], HALF = [.0243, .0243, .0545], GLASS_ = { r0: 1.385, r1: 1.715, a: .1235, z: .034, slope: .10 }, /* the tray of the keys: its middle, how far it slides out, where its nine tabs stand and between which radii, all as in model.py */ TRAY = { c: .51, h: .134, out: .42, r0: 1.576, r1: 1.838, z: -.600, half: .0122, at: Array.from({ length: 9 }, (_, i) => .51 + .02644 * (4 - i) + (i < 2 ? .007 : i > 6 ? -.007 : 0)) }, CELL = .25 / 7, BASE = 2.03, WATER = -2.30, FOOT = 1.70, CRANK = .345, ZC = -.351;
  const V = { add: (a, b) => [a[0] + b[0], a[1] + b[1], a[2] + b[2]], sub: (a, b) => [a[0] - b[0], a[1] - b[1], a[2] - b[2]], mul: (a, k) => [a[0] * k, a[1] * k, a[2] * k], dot: (a, b) => a[0] * b[0] + a[1] * b[1] + a[2] * b[2], cross: (a, b) => [a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0]], unit: a => { const l = Math.hypot(a[0], a[1], a[2]) || 1; return [a[0] / l, a[1] / l, a[2] / l]; }, mix: (a, b, k) => [a[0] + (b[0] - a[0]) * k, a[1] + (b[1] - a[1]) * k, a[2] + (b[2] - a[2]) * k] };
  const I = [1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1], mul = (a, b) => { const o = new Array(16); for (let c = 0; c < 4; c++) for (let r = 0; r < 4; r++) o[c * 4 + r] = a[r] * b[c * 4] + a[4 + r] * b[c * 4 + 1] + a[8 + r] * b[c * 4 + 2] + a[12 + r] * b[c * 4 + 3]; return o; }, all = (...m) => m.reduce(mul);
  const move = (x, y, z) => [1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, x, y, z, 1], size = k => [k, 0, 0, 0, 0, k, 0, 0, 0, 0, k, 0, 0, 0, 0, 1], rx = a => { const c = Math.cos(a), s = Math.sin(a); return [1, 0, 0, 0, 0, c, s, 0, 0, -s, c, 0, 0, 0, 0, 1]; }, ry = a => { const c = Math.cos(a), s = Math.sin(a); return [c, 0, -s, 0, 0, 1, 0, 0, s, 0, c, 0, 0, 0, 0, 1]; }, rz = a => { const c = Math.cos(a), s = Math.sin(a); return [c, s, 0, 0, -s, c, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1]; }, turn = a => rz(-a * TAU);
  const look = (e, t) => { const z = V.unit(V.sub(e, t)), x = V.unit(V.cross([0, 0, 1], z)), y = V.cross(z, x); return [x[0], y[0], z[0], 0, x[1], y[1], z[1], 0, x[2], y[2], z[2], 0, -V.dot(x, e), -V.dot(y, e), -V.dot(z, e), 1]; };
  const apply = (m, p) => [0, 1, 2, 3].map(r => m[r] * p[0] + m[4 + r] * p[1] + m[8 + r] * p[2] + m[12 + r]), ring = (a, r = READ, z = TOP) => [Math.sin(a * TAU) * r, Math.cos(a * TAU) * r, z];
  /* where the light comes from in the evening, at night and at dawn, and its colour */
  const KEYS = [[.78, .50, .46], [.10, .24, 1], [-.80, .46, .56]].map(V.unit), KEYC = [[5.6, 3.25, 1.85], [3.1, 2.75, 2.35], [5.4, 3.9, 3.0]];

  const camera = (q, w, h) => { const near = .15, far = 40, f = 1 / Math.tan(q.fov / 2), asp = w / h, look_ = look(q.eye, q.target); return mul([f / asp, 0, 0, 0, 0, f, 0, 0, -q.shift[0], -q.shift[1], (far + near) / (near - far), -1, 0, 0, 2 * far * near / (near - far), 0], look_); };
  /* a flower never touches the next one: it opens as far as its own half of the way between the two allows. Half its width in 1/840 of a turn, and how open it is then (measured: stage.mjs measures it again) */
  const WIDTH = [[8, 0], [10.8, .30], [13.2, .35], [15.7, .40], [20.6, .50], [26.1, .60], [30.6, .70], [33.6, .80], [36.2, .90], [37.8, 1.1], [39.8, 1.3]], room = g_ => { const w = g_ * 420 - 1.8; let i = 1; while (i < WIDTH.length - 1 && WIDTH[i][0] < w) i++; const [a, b] = [WIDTH[i - 1], WIDTH[i]]; return Math.max(0, Math.min(1.3, a[1] + (b[1] - a[1]) * (w - a[0]) / (b[0] - a[0]))); }, /* and the other way round: how far apart two that are so open have to be */ need = o => { let i = 1; while (i < WIDTH.length - 1 && WIDTH[i][1] < o) i++; const [a, b] = [WIDTH[i - 1], WIDTH[i]]; return (a[0] + (b[0] - a[0]) * (o - a[1]) / (b[1] - a[1]) + 1.8) / 420; };
  const apart = N => N.map((n, j) => { let d = 1; N.forEach((m, i) => { if (i !== j) { const x = Math.abs(n.a - m.a) % 1; d = Math.min(d, x, 1 - x); } }); return { ...n, open: Math.min(n.open, room(d)) }; });
  /* ---- where everything stands ---- */
  const pieces = q => {
    const L = [['static'], ['platter', turn(q.spin)], ['crank', all(move(...ring(CRANK, 1.830, -.300)), turn(CRANK), ry(q.crank), size(1.25))]], fr = (x, z) => all(move(x, -1.58, ZC - .035 + z), rx(Math.PI / 2));
    L.push(['gear1', all(fr(-.250, 0), rz(q.gear))], ['gear2', all(fr(-.068, .026), rz(-q.gear * 48 / 11 + .1))], ['gear3', all(fr(.052, .008), rz(q.gear * 48 / 11 * 40 / 9))], ['gov', all(move(.25, -1.58, ZC - .097), ry(Math.PI / 2), rz(q.gear * 16))]);
    for (let j = 0; j < 3; j++) { const n = q.needles[j], R = turn(n.a); L.push(['carriage', R, n], ['arm', all(R, move(0, RAIL, PIVOT), rx(-.17 * n.lift - 1.02 * (n.fold || 0)), move(0, -RAIL, -PIVOT)), n]); }
    q.sliders.forEach((v, i) => { const a = MIDS[i] + SPANS[i] * (1 - 2 * v); L.push(['cap', all(move(...ring(a, SLOT, 0)), turn(a)), { hot: q.hotCap === i ? .5 : 0 }]); }); for (const b of q.beads) if (b.k > .01) L.push(['bead', all(move(...b.p), size(b.k)), b]);
    if (q.tray > 0) { const out = move(0, -TRAY.out * q.tray, 0); L.push(['tray', out]); /* a tab at rest lies in the glass; up, it leans towards whoever looks */ q.tabs.forEach((t, i) => L.push(['tab', all(out, turn(TRAY.at[i]), move(0, TRAY.r1, TRAY.z - .0125 * (1 - Math.min(1, t.up * 8))), rx(-.49 * t.up)), { ...t, cell: i }])); } return L;
  };
  /* ---- the shapes. Each point was guessed from the triangle next door and only the miss was sent (gramophone/small.py): here the same guess is made and put right ---- */
  function shapes(info, pack) {
    const nv = info.vertices, ni = info.indices, verts = new Int16Array(nv * 10), index = new Uint32Array(ni); {
      let o = 0, top = 0; const next = () => { const a = pack.subarray(o, o + nv); o += nv; return a; }; for (let i = 0; i < ni; i++) { const v = top - (pack[i] | pack[ni + i] << 8 | pack[2 * ni + i] << 16); index[i] = v; if (v === top) top++; } o = 3 * ni;
      const near = new Int32Array(nv * 3).fill(-1), seen = new Uint8Array(nv), SIZE = 1 << 20, name = new Float64Array(SIZE).fill(-1), third = new Int32Array(SIZE), at = (a, b) => { const k = a < b ? a * nv + b : b * nv + a; let h = Math.imul(a ^ b, 0x9E3779B1) + Math.imul(a + b, 0x85EBCA6B) >>> 12; while (name[h] >= 0 && name[h] !== k) h = h + 1 & SIZE - 1; name[h] = k; return h; };
      for (let i = 0; i < ni; i += 3) { for (let k = 0; k < 3; k++) { const v = index[i + k]; if (seen[v]) continue; seen[v] = 1; const b = index[i + (k + 1) % 3], c = index[i + (k + 2) % 3]; if (seen[b] && seen[c]) { const h = at(b, c); near[v * 3] = b; near[v * 3 + 1] = c; near[v * 3 + 2] = third[h] - 1; } } for (let k = 0; k < 3; k++) third[at(index[i + k], index[i + (k + 1) % 3])] = index[i + (k + 2) % 3] + 1; }
      const x = new Int32Array(nv), back = (d, across, wrap) => { for (let v = 0; v < nv; v++) { const b = near[v * 3], c = near[v * 3 + 1], e = near[v * 3 + 2], z = d(v); let p = v ? x[v - 1] : 0; if (across && b >= 0) p = e >= 0 ? x[b] + x[c] - x[e] : x[b] + x[c] >> 1; x[v] = wrap(p + (z >> 1 ^ -(z & 1))); } }, bytes = new Uint8Array(verts.buffer);
      for (const [c, bits, across] of [[0, 0, 1], [1, 0, 1], [2, 0, 1], [4, 6, 0], [5, 6, 0], [6, 0, 1], [7, 0, 1]]) { const l = next(), h = next(); back(v => l[v] | h[v] << 8, across, y => y << 16 >> 16); for (let v = 0; v < nv; v++) verts[v * 10 + c] = x[v] << bits; }
      for (const [c, bits, how] of [[6, 0, 2], [7, 2, 0], [16, 1, 1], [17, 1, 1], [18, 1, 1]]) { const l = next(); if (how < 2) back(v => l[v], how, y => y & 255); for (let v = 0; v < nv; v++) bytes[v * 20 + c] = (how < 2 ? x[v] : l[v]) << bits; }
    }
    return { nv, ni, verts, index };
  }
  /* when nobody touches anything, only the water and the slow breath of the eye go on, less than a tenth of a point from one picture to the next. Then the machine is drawn every second time, and between two of them only the letters and lines are, if they have changed at all. Whatever moves for real is drawn every time */
  function watch() {
    const still_ = { a: [], b: [], e: [], n: 0, odd: 0 }, NEAR = 7e-4, HERE = 2e-4, LIGHT = 1.5e-2;
    return (q, fresh, sent) => {
      const L = still_.b, E_ = still_.e; let i = 0; const put = (v, e) => { if (typeof v === 'number') { L[i] = v; E_[i++] = e; } else for (const x of v) { L[i] = x; E_[i++] = e; } };
      /* the eye is far or near: what one sees is the angle that it has gone, an eighth of a point on a sharp screen */ put(q.eye, 1.3e-4 * Math.hypot(...V.sub(q.eye, q.target))); put(q.target, NEAR); put([q.fov, q.crank, q.gear, q.spin, ...q.shift, ...q.sliders, ...q.glass, ...q.legs, ...q.rowK], HERE); put([q.key, q.envA, q.hotCap, q.beads.length, q.marks.length, q.lamps, ...(q.brush || [9, 9, 9])], 1e-9); put([q.focus, q.blur, q.keyK, q.dim, q.envT, q.glow, q.play, ...q.days, ...q.when, ...q.blue, ...q.gold, ...q.neck, ...q.lampC], LIGHT); put(q.lampP, HERE); if (q.tray) { put(q.tray, HERE); for (const t of q.tabs) { put(t.up, HERE); put([t.hot, t.lit], LIGHT); } }
      for (const n of q.needles) { put([n.a, n.lift, n.fold, n.open], HERE); put([n.lit, n.ring, n.hot, ...n.c], LIGHT); } for (const b of q.beads) { put(b.p, HERE); put([b.k, b.lit, ...b.c], LIGHT); } for (const m of q.marks) { put(m.a, HERE); put(m.k, LIGHT); }
      let same = !q.flow && !fresh && still_.a.length === i && q.cuts[0] === sent; for (let k = 0; k < 16; k += 4) if (q.swell[k] < 1 || q.waves[k] < 1) same = false; for (let k = 0; k < i && same; k++) if (Math.abs(L[k] - still_.a[k]) > E_[k]) same = false;
      still_.n = same ? still_.n + 1 : 0; still_.odd = same && still_.n > 48 ? still_.odd ^ 1 : 0; if (still_.odd) return true; L.length = i; still_.b = still_.a; still_.a = L; return false;
    };
  }
  const film = () => { /* a film curve with a firm toe, after Uchimura */ const m = .20, a = 1.05, c = 1.42, l0 = (1 - m) * .30 / a, S0 = m + l0, S1 = m + a * l0, C2 = a / (1 - S1), ss = x => { x = Math.max(0, Math.min(1, x)); return x * x * (3 - 2 * x); }, f = Float32Array.from({ length: 1024 }, (_, i) => { const x = (i / 1023) ** 2 * 16, w0 = 1 - ss(x / m), w2 = x >= m + l0 ? 1 : 0; return m * Math.pow(x / m, c) * w0 + (m + a * (x - m)) * (1 - w0 - w2) + (1 - (1 - S1) * Math.exp(-C2 * (x - S0))) * w2; }); return f; };
  const files = k => (document.querySelector(`[data-${k}]`)?.dataset[k] || '').split(' ').filter(Boolean), scripts = k => Promise.all(files(k).filter(f => /\.js(\?|$)/.test(f)).map(script));
  const get = async f => { const r = await fetch(document.querySelector(`link[href*="/${f}"]`)?.href || files('gl').find(x => x.includes('/' + f))); if (!r.ok) throw Error(f + ' ' + r.status); return r; }, picture = async f => createImageBitmap(await (await get(f)).blob(), { premultiplyAlpha: 'none', colorSpaceConversion: 'none' });
  const load = () => Promise.all([get('machine.json').then(r => r.json()), get('machine.gz').then(async r => new Uint8Array(await new Response(r.body.pipeThrough(new DecompressionStream('gzip'))).arrayBuffer())), picture('wood.webp'), picture('surface.webp')]);

  window.Machine = { TAU, A0, RAIL, READ, PIVOT, TOP, SLOT, SPANS, MIDS, HALF, TRAY, CELL, BASE, WATER, FOOT, CRANK, ZC, V, I, mul, all, move, size, rx, ry, rz, turn, look, apply, ring, KEYS, KEYC, camera, need, apart, pieces, shapes, watch, film, load, picture, K: { TAU, A0, RAIL, READ, PIVOT, TOP, SLOT, SPANS, MIDS, HALF, GLASS: GLASS_, CELL, BASE, WATER, FOOT, CRANK, ZC, KEYS, TRAY } };

  /* ---- who draws it. The page says where the files of each engine are; a card that cannot, or a visitor who asks for ?webgl, gets the old one ---- */
  const script = src => new Promise((ok, no) => { const e = document.createElement('script'); e.src = src; e.async = false; /* side by side, but one after another when they run */ e.onload = ok; e.onerror = () => no(Error('did not load: ' + src)); document.head.append(e); });
  const fell = () => { try { return Date.now() - sessionStorage.getItem('gpu-lost') < 6e4; } catch { return false; } };
  window.Gramophone = async canvas => {
    /* a card that has just been lost is not asked twice in the same minute */
    if (navigator.gpu && files('gpu').length && !/[?&]webgl\b/.test(location.search) && !fell()) try {
      await scripts('gpu'); const E = await window.Scene(canvas); if (E) { E.G.lost.then(() => { try { sessionStorage.setItem('gpu-lost', Date.now()); } catch { /* nothing can be remembered but in the address */ history.replaceState(history.state, '', '?webgl' + location.hash); } for (const e of ['webglcontextlost', 'webglcontextrestored']) canvas.dispatchEvent(new Event(e, { cancelable: true })); }); return E; }
    } catch (e) { console.warn('WebGPU: ' + e.message); }
    if (!window.Machine.gl) await scripts('gl'); return window.Machine.gl(canvas);
  };
})();
