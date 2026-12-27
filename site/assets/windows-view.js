/* The stage of the board and its house. Everything on it knows where it has to be and goes there by itself. The story only says what it wants, so whoever goes
   past a scene quickly finds nothing half done: what is on its way changes its goal */
(function (root) {
  'use strict';
  const { clamp, mix, swing, glide, follow } = Flat, { EMPTY, DOT, House } = Light, { tip, along } = Theatre, { calm } = Shell;
  /* a window has the same name on every board: the two rows, and the two columns. A small board is two rows of a large one, with some columns that are not shown */
  const H = { 2: new House(2), 14: new House(14), 16: new House(16) }, name = (i, j, k) => (j * (j - 1) / 2 + i) * 6 + k, WIN = [], IDS = {}; for (const m of [16, 14, 2]) IDS[m] = H[m].list.map(w => { const id = name(w.i, w.j, w.k); WIN[id] = w; return id; });
  const N = 64, ALL = WIN.length, half = v => v >= 0, rowsOf = who => who.length / 4;

  /* ---- the measures: a square is 1 wide ---- */
  const TOP = .7, BASE = .42, SQ = .465, WALL = .17, PLINTH = .34, DOWN = -.78, RISE = .22, TOWER = .5, STEP = .12, OUT = .34, SWELL = 1.2, GABLE = [[.72, 0, .3], [.36, .3, .56]], GROUND = 0, PAPER = 1, GOLD = 2, RED = 3, BLUE = 4, INK = 5, SHUT = 6, LINE = 7, SLEEP = 8;
  const SKIN = { light: { day: ['tint', '#fbf6ec', '#f8b51c', '#d5381f', '#2447d6', '#1b1a22', '#45424f', '#fffdf6', '#8496e8'], night: ['#211d38', '#8f89a8', '#ffc12e', '#c5472f', '#5f7bff', '#0c0b14', '#2b2742', '#f4f0e6', '#3d4784'] }, dark: { day: ['tint', '#efe6da', '#fbbb2a', '#e2553c', '#5f7bff', '#17131c', '#46404f', '#fffdf6', '#5b6cc4'], night: ['#17142a', '#857f9e', '#ffc12e', '#c5472f', '#5f7bff', '#090810', '#262239', '#f4f0e6', '#36407a'] } };
  const rgb = c => c.startsWith('#') ? [1, 3, 5].map(i => parseInt(c.slice(i, i + 2), 16) / 255) : c.match(/[\d.]+/g).slice(0, 3).map(v => (c.startsWith('color') ? 1 : 1 / 255) * v);
  const dress = () => { const i = document.createElement('i'); i.hidden = true; i.style.color = 'var(--combinatorics)'; document.body.append(i); const tint = getComputedStyle(i).color; i.remove(); const s = SKIN[Shell.isDark() ? 'dark' : 'light']; now.skin = { day: s.day.flatMap(c => rgb(c === 'tint' ? tint : c)), night: s.night.flatMap(rgb), own: [0, 0, 1, 0, .1, 0, 0, .5, 0], cool: [.62, .55, .68], deep: [.5, .48, .62] }; document.documentElement.style.setProperty('--night', s.night[0]); };

  /* ---- what the story and the stage both know ---- */
  const now = { W: 0, H: 0, side: true, settle: true, clock: 0, tide: 0, pulling: false, skin: null }; /* the story adds step(dt), which moves what goes by its hand and says whether something still moves, and landed(), for when the last piece is down */
  const S = n => ({ x: new Float32Array(n), v: new Float32Array(n) }), have = Array(N).fill(EMPTY), want = Array(N).fill(EMPTY), hold = new Float32Array(N), lift = S(N), fall = S(N), sea = S(N), gold = new Float32Array(N).fill(1), dim = new Float32Array(N).fill(1), mark = new Float32Array(N);
  const flap = S(ALL), open = new Float32Array(ALL).fill(1), wait = new Float32Array(ALL), pop = S(ALL), lean = new Float32Array(ALL); flap.x.fill(1);
  /* for each pair, at its first square: whether light goes over it, and the spark on its way. For each half: where it looks */
  const awake = new Uint8Array(N).fill(1), will = new Uint8Array(N).fill(1), nap = new Float32Array(N), pulse = Array.from({ length: N }, () => ({ t: 9, way: 1 })), face = new Float32Array(N), glow = new Float32Array(N);
  const V = {}, aim = {}; for (const k of ['x', 'y', 'z', 'side', 'high', 'far', 'u', 'v', 'fold', 'tall', 'rows', 'cols']) { V[k] = { x: 0, v: 0 }; aim[k] = 0; } V.rows.x = aim.rows = 14; V.cols.x = aim.cols = 4;
  /* the six windows of two rows share a brick: three in front of three on the large board, one beside the other on a small one. x: from the middle, w: half the width, a and b: from which height to which */
  const PLACES = { 4: [[-.304, .127, 0, .5], [0, .127, 0, .5], [.304, .127, 0, .5], [-.304, .127, .5, 1], [0, .127, .5, 1], [.304, .127, .5, 1]], 3: [[-.304, .127, 0, 1], [.304, .127, 0, 1], [.44, 0, 0, 1], [0, .127, 0, 1], [.44, 0, 0, 1], [.44, 0, 0, 1]], 2: [[0, .431, 0, 1], [.44, 0, 0, 1], [.44, 0, 0, 1], [.2, 0, 0, 1], [.44, 0, 0, 1], [.44, 0, 0, 1]] }, slot = PLACES[4].map(p => p.map(x => ({ x, v: 0 })));
  const at = (...L) => L.map(x => ({ x, v: 0 }));
  /* the rectangle that is shown, by two of its corners, and the ring that flies from it to its window; the piece in the hand; the loose half of a pair, and the first one; and the last piece while it is in the air */
  const frame = { on: 0, show: 0, a: at(3, 0), b: at(7, 2), to: [3, 0, 7, 2], fly: 0, lines: 1, ring: at(0, 1, .1, .1), window: -1 }, hand = { kind: DOT, on: 0, want: 0, late: 0, at: at(0, 2, 0), c: 0 }, rope = { from: null, at: at(0, 0, 0), to: null, bad: false, h: 0, v: 0 }, air = { a: 0, b: 1, y: { x: 14, v: 0 }, to: 14, rest: 1.4, size: 1, down: false };
  const moon = { x: 0, y: 0, p: 1, inside: 0, want: 0, wait: 0, from: null }, gust = { t: 9, c: 0 }, GUST = .075, cursor = { c: 0, on: false }; let over = -1;

  /* a row of springs at once */
  const spring = (s, i, to, dt, k, c, eps = .0015) => { if (calm.matches || now.settle) { s.x[i] = to; s.v[i] = 0; return false; } if (s.x[i] === to && !s.v[i]) return false; for (let n = 0; n < 2; n++) { s.v[i] += ((to - s.x[i]) * k - s.v[i] * c) * dt / 2; s.x[i] += s.v[i] * dt / 2; } if (Math.abs(to - s.x[i]) + Math.abs(s.v[i]) * .05 > eps) return true; s.x[i] = to; s.v[i] = 0; return false; };
  const go = (o, to, dt, rate, eps = .0008) => { if (now.settle) { o.x = to; o.v = 0; return false; } return glide(o, to, dt, rate, eps); }, all = (L, to, dt, rate) => { let busy = false; L.forEach((o, i) => { busy = go(o, to[i], dt, rate) || busy; }); return busy; };
  const line = (o, k, to, up, down) => { if (o[k] === to) return false; o[k] = calm.matches || now.settle ? to : to > o[k] ? Math.min(to, o[k] + up) : Math.max(to, o[k] - down); return true; };
  const pairAt = c => half(have[c]) && have[have[c]] === c ? Math.min(c, have[c]) : -1, hidden = c => V.rows.x <= (c >> 2) || V.cols.x <= (c & 3), towards = (dx, dz) => Math.atan2(-dz, dx), looks = c => towards((have[c] >> 2) - (c >> 2), (have[c] & 3) - (c & 3));
  const windowOf = (x, y, m = 16) => IDS[m][H[m].of[4 * m * x + y] - 1], dist = (w, c) => Math.hypot((WIN[w].i + WIN[w].j) / 2 - (c >> 2), (WIN[w].j - WIN[w].i) * .8 + 1);

  function move(dt) {
    let busy = false; const still = calm.matches || now.settle, cols = Math.round(aim.cols); now.clock += dt;
    for (const k in V) busy = go(V[k], aim[k], dt, k === 'rows' ? aim.rows > V.rows.x ? 2.7 : 4 : 4.2, k === 'far' ? .01 : .0006) || busy; slot.forEach((o, k) => { busy = all(o, PLACES[cols][k], dt, 5) || busy; });
    /* the rectangle goes from place to place like a wave: a corner that is between two squares lifts both of them a little */
    const f = frame; busy = all([...f.a, ...f.b], f.to, dt, 15) || busy; const [fi, fa, fj, fb] = f.to, flat = fi === fj || fa === fb, high = TOWER * (1 - .5 * small()), [ri, ra] = f.a.map(o => o.x), [rj, rb] = f.b.map(o => o.x), i0 = Math.min(ri, rj), i1 = Math.max(ri, rj), a0 = Math.min(ra, rb), a1 = Math.max(ra, rb), bump = d => swing(clamp(1 - Math.abs(d))), tower = (i, a) => { if (!f.on || flat) return 0; const r = Math.max(bump(i - i0), bump(i - i1)), s = Math.max(bump(a - a0), bump(a - a1)); return Math.max(high * r * s, STEP * clamp(1 + Math.min(i - i0, i1 - i)) * clamp(1 + Math.min(a - a0, a1 - a))); }, pointed = f.on && f.fly > .6 && !flat ? windowOf(4 * fi + fa, 4 * fj + fb) : -1;
    for (let c = 0; c < N; c++) {
      const same = have[c] === want[c]; let to = Math.max(mark[c], tower(c >> 2, c & 3));
      if (!same) { busy = true; if (still || hidden(c)) { have[c] = want[c]; gold[c] = have[c] === EMPTY ? 1 : 0; fall.x[c] = fall.v[c] = 0; if (half(have[c])) face[c] = looks(c); } else if (hold[c] > 0) hold[c] -= dt; else { to = DOWN; if (lift.x[c] < DOWN + .1) { have[c] = want[c]; fall.x[c] = fall.v[c] = 0; gold[c] = have[c] === EMPTY ? 1 : 0; if (half(have[c])) face[c] = looks(c); } } }
      busy = spring(lift, c, to, dt, same ? 230 : 340, same ? 21 : 36) || busy;
      if (fall.x[c] > 0 || fall.v[c]) { busy = true; fall.v[c] -= 26 * dt; fall.x[c] += fall.v[c] * dt; if (fall.x[c] <= 0) { const hit = -fall.v[c]; fall.x[c] = 0; fall.v[c] = hit > 2 ? hit * .16 : 0; if (hit > 2) knock(c, hit); } }
      const g = c === rope.from && rope.h < .12 ? 0 : have[c] === EMPTY || fall.x[c] > .12 ? dim[c] : 0; if (gold[c] !== g) { gold[c] = still ? g : follow(gold[c], g, dt, 13, .004); busy = true; }
      if (half(have[c])) { const d = Math.atan2(Math.sin(looks(c) - face[c]), Math.cos(looks(c) - face[c])); if (Math.abs(d) > .002 && !still) { face[c] += d * (1 - Math.exp(-dt * 14)); busy = true; } else face[c] = looks(c); }
      if (!now.tide) busy = spring(sea, c, 0, dt, 60, 14) || busy; glow[c] = 0;
    }
    for (let x = 0; x < N; x++) {
      const y = have[x], ok = y > x && have[y] === x;
      if (nap[x] > 0) { nap[x] -= dt; busy = true; if (still || nap[x] <= 0) { nap[x] = 0; awake[x] = will[x]; } }
      const q = pulse[x]; if (q.t < 1.4) { q.t += dt * 1.9; busy = true; if (still || !ok) q.t = 9; else { const [a, b] = q.way > 0 ? [x, y] : [y, x], bump = v => Math.max(0, 1 - Math.abs(v)); glow[a] = bump(q.t / .3); glow[b] = q.t > .7 ? bump((q.t - 1) / .4) : 0; } }
    }
    for (let w = 0; w < ALL; w++) { if (flap.x[w] === open[w] && !flap.v[w] && !(wait[w] > 0) && w !== pointed && !lean[w] && !pop.x[w] && !pop.v[w]) continue; if (wait[w] > 0 && !still) { wait[w] -= dt; busy = true; } else if (spring(flap, w, open[w], dt, 210, 22, .004)) busy = true; if (spring(pop, w, w === pointed ? 1 : lean[w], dt, 190, 19, .004)) busy = true; }
    if (gust.t < 2) { const a = gust.t; gust.t = still ? 9 : a + dt; busy = true; if (!still) { const turn = d => d * GUST >= a && d * GUST < gust.t; for (const w of IDS[14]) if (turn(dist(w, gust.c))) flap.v[w] -= 11; for (let c = 0; c < 56; c++) if (turn(Math.hypot((c >> 2) - (gust.c >> 2), 1))) lift.v[c] += 2.4; } }
    /* the ring on the wall goes with it. The first time it has to fly there */
    busy = line(f, 'show', f.on, dt * 2.8, dt * 5) || busy; busy = line(f, 'fly', f.on && f.lines && !flat ? 1 : 0, f.show > .8 ? dt * 1.7 : 0, dt * 5) || busy; if (f.window >= 0) { const p = pane(f.window), s = 2.4 - 1.28 * small(), to = [p.x, p.h, p.hx * s + .04, p.hy * s + .04]; if (f.fly < .05) f.ring.forEach((o, i) => { o.x = to[i]; o.v = 0; }); else busy = all(f.ring, to, dt, 13) || busy; }
    if (hand.late > 0) { hand.late -= dt; busy = true; } else busy = line(hand, 'on', hand.want, dt * 5, dt * 7) || busy; if (hand.on > 0 || hand.want) { const p = waits(); if (hand.on <= .02) hand.at.forEach((o, i) => { o.x = p[i] + (i === 1 ? .5 : 0); o.v = 0; }); else busy = all(hand.at, p, dt, 20) || busy; }
    if (rope.from !== null) { if (rope.to) busy = all(rope.at, rope.to, dt, 24) || busy; if (rope.h > 0) { busy = true; rope.v -= 26 * dt; rope.h += rope.v * dt; if (still || rope.h <= 0) { rope.h = 0; knock(rope.from, -rope.v); } } }
    if (air.y.x !== air.to || air.y.v) { busy = true; if (still) { air.y.x = air.to; air.y.v = 0; } else if (air.to <= 0) { air.y.v -= 17 * dt; air.y.x += air.y.v * dt; if (air.y.x <= 0) { air.y.x = air.y.v = 0; now.landed(); } } else glide(air.y, air.to, dt, air.to > 2 ? 9 : 5.5); if (still && !air.to) now.landed(); }
    /* the night or the day comes in as a circle. If it is called back halfway, it goes back */
    if (still) { moon.inside = moon.want; moon.p = 1; moon.wait = 0; } else if (moon.wait > 0) { moon.wait -= dt; busy = true; } else if (moon.inside !== moon.want) { busy = true; if (moon.p >= 1) { moon.inside = moon.want; moon.p = 0; const s = moon.from === null ? lens.see([0, TOP, 0]) : lens.see(place(moon.from)); moon.x = s[0]; moon.y = s[1]; } else if ((moon.p -= dt / .5) <= 0) { moon.inside = moon.want; moon.p = 1; } } else if (moon.p < 1) { moon.p = Math.min(1, moon.p + dt / 1.05); busy = true; }
    if (now.step(dt)) busy = true; if (dusk()) busy = true; now.settle = false; return busy;
  }
  /* a piece that lands pushes its square down, and the ones around it a little */
  const around = c => { const i = c >> 2, a = c & 3, L = []; for (const [p, q] of [[-1, 0], [1, 0], [0, -1], [0, 1]]) { const j = i + p, b = a + q; if (j >= 0 && j < 16 && b >= 0 && b < 4) L.push(4 * j + b); } return L; }, knock = (c, hit) => { lift.v[c] -= hit * .62; for (const d of around(c)) lift.v[d] -= hit * .16; };

  /* ---- the picture ---- */
  const lens = new Theatre.Lens(), T = new Theatre.Troupe(), X = r => r - (V.rows.x - 1) / 2, Z = a => a - (V.cols.x - 1) / 2, /* how much of a square is there while its row or its column comes. The sea lifts it when the board under it is wide enough */ grown = c => Math.min(clamp(V.rows.x - (c >> 2)), clamp(V.cols.x - (c & 3))), high = c => TOP + lift.x[c] + sea.x[c] * clamp((grown(c) - .78) / .22), place = c => [X(c >> 2), high(c), Z(c & 3)];
  /* a point of the wall: along the board, up from the hinge, and out of the wall */
  const hinge = () => -V.cols.x / 2 - .42, onwall = (x, h, d, f = V.fold.x, z = hinge()) => [x, .04 + h * Math.sin(f) + d * Math.cos(f), z - h * Math.cos(f) + d * Math.sin(f)];
  /* how small the board is: a small house is as wide as its board, stands higher, and its window comes out less */
  const small = () => clamp(3 - V.rows.x), wide = () => 1 + .75 * small(), foot = (rows = V.rows.x) => PLINTH + .34 * clamp(3 - rows), out = () => OUT * (1 - .5 * small());
  /* one of the six places of a window in its brick, and a window */
  const cell = (k, tall) => { const u = wide(), [x, hx, a, b] = slot[k].map(o => o.x), g = .066, s = .022, inner = tall - 2 * g, lo = g + a * inner + s * Math.min(1, a * 2), hi = g + b * inner - s * Math.min(1, (1 - b) * 2); return { x: x * u, h: foot() + (lo + hi) / 2, hx: hx * u, hy: (hi - lo) / 2 }; };
  const pane = (w, tall = V.tall.x) => { const { i, j, k } = WIN[w], c = cell(k, tall); return { x: X((i + j) / 2) + c.x, h: c.h + (j - i - 1) * tall, hx: c.hx, hy: c.hy }; };
  const rod = (a, b, r, c) => { const l = Math.hypot(b[0] - a[0], b[1] - a[1], b[2] - a[2]); if (l > 1e-4) T.addBox((a[0] + b[0]) / 2, (a[1] + b[1]) / 2, (a[2] + b[2]) / 2, l / 2 + r, r, r, 0, c, c, 0, 0, along(a, b)); };
  /* half of a pair looks at the angle t, and stands a little towards it, so that it lies in the middle of its square; k: how much of the spark it has */
  const piece = (x, y, z, t, c, k = 0, s = 1) => T.addHalf(x + Math.cos(t) * .115 * s, y + .085 * s, z - Math.sin(t) * .115 * s, .37 * s, .085 * s, .032 * s, t, c, GOLD, k);
  /* a whole pair is a disc that is cut in two. e: how far its halves are on their way to a and b */
  const whole = (m, a, b, t, e, s) => { for (const [p, u] of [[a, t], [b, t + Math.PI]]) piece(mix(m[0] - Math.cos(u) * .13 * s, p[0], e), mix(m[1], p[1], e), mix(m[2] + Math.sin(u) * .13 * s, p[2], e), u, BLUE, 0, mix(s, 1, e)); };
  /* how high a spark flies from one half to the other */
  const reach = (a, b) => .4 + .125 * Math.hypot(a[0] - b[0], a[2] - b[2]), top = c => { const p = place(c); p[1] += .17 + fall.x[c]; return p; };
  const pairOf = (a, b, c) => { const t = towards(b[0] - a[0], b[2] - a[2]); piece(a[0], a[1] - .17, a[2], t, c); piece(b[0], b[1] - .17, b[2], t + Math.PI, c); };
  function compose() {
    T.clear(); const rows = V.rows.x, cols = V.cols.x, f = V.fold.x, q = tip(f - Math.PI / 2), tall = V.tall.x; T.addBox(0, BASE / 2, 0, rows / 2 + .13, BASE / 2, cols / 2 + .13, .03, INK);
    T.layer = 1; T.addBox(...onwall(0, foot() / 2, 0), rows / 2 + .13, foot() / 2, WALL, .02, INK, INK, 0, 0, q);
    for (let d = 1; d < 16; d++) { const k = clamp(rows - d); if (k <= 0) break; T.addBox(...onwall(0, foot() + (d - 1) * tall + tall * k / 2, 0), Math.max(.05, ((rows - 1 - d) / 2 + .6 * k) * wide()), tall * k / 2 + .002, WALL, .012, INK, INK, 0, 0, q); }
    { const s = small(); if (s > 0) for (const [w, a, b] of GABLE) T.addBox(...onwall(0, foot() + tall + (a + b) / 2 * s, 0), w, (b - a) / 2 * s + .002, WALL, .012, INK, INK, 0, 0, q); }
    T.layer = 2; const C = slot.map((_, k) => cell(k, tall)), sf = Math.sin(f), cf = Math.cos(f), z0 = hinge(), come = out(), grow = 4 * (1 - .92 * small()); for (let w = 0; w < ALL; w++) { const W = WIN[w], k = clamp(rows - W.j), p = C[W.k]; if (k <= .5 || slot[W.k][1].x < .012) continue; const z = pop.x[w], big = k + Math.max(0, z - .7) * grow, px = p.x + (W.i + W.j - rows + 1) / 2, ph = p.h + (W.j - W.i - 1) * tall, d = WALL + .014 + z * come, r = flap.x[w] === 1 ? q : tip(f - Math.PI / 2 - (1 - flap.x[w]) * Math.PI), y = .04 + ph * sf + d * cf, zz = z0 - ph * cf + d * sf; T.addPane(px, y, zz, p.hx * big, p.hy * big, .011 + Math.max(0, z) * .02, GOLD, SHUT, r); /* a large window has bars, which turn with it */ if (p.hx > .2) { const o = [px, y, zz]; const e = .026 + Math.max(0, z) * .02; T.addBox(...o, p.hx * big, .024, e, 0, INK, INK, 0, 0, r); if (p.hx > .4) T.addBox(...o, .024, p.hy * big, e, 0, INK, INK, 0, 0, r); } }
    T.layer = 3; for (let c = 0; c < N; c++) {
      const k = grown(c); if (k <= 0) continue; const [x, y0, z] = place(c), y = y0 - (1 - k) * 1.3, v = have[c], h = (y - BASE) / 2; if (h <= 0) continue; T.addBox(x, y - h, z, SQ, h, SQ, Math.min(.035, h), PAPER, GOLD, gold[c], Theatre.TOP);
      if (v === DOT) T.addDisc(x, y + .1 + fall.x[c], z, .325, .1, .035, RED); else if (half(v)) { const p = pairAt(c); piece(x, y + fall.x[c], z, face[c], p < 0 || awake[p] ? BLUE : SLEEP, glow[c]); }
    }
    T.layer = 4; for (let x = 0; x < N; x++) { const p = pulse[x]; if (!(p.t > 0 && p.t < 1)) continue; const a = top(x), b = top(have[x]), u = swing(p.way > 0 ? p.t : 1 - p.t); T.addDisc(mix(a[0], b[0], u), mix(a[1], b[1], u) + Math.sin(u * Math.PI) * reach(a, b) + .06, mix(a[2], b[2], u), .115, .05, .02, GOLD); }
    if (hand.on > 0) { const s = swing(hand.on), [x, y, z] = hand.at.map(o => o.x); if (hand.kind === DOT) T.addDisc(x, y + .1, z, .325 * s, .1 * s, .035 * s, RED); else whole([x, y, z], [x, y, z], [x, y, z], 0, 0, s); }
    if (rope.from !== null) { const a = top(rope.from); a[1] += rope.h; if (rope.to) pairOf(a, rope.at.map((o, i) => o.x + (i === 1 ? .17 : 0)), rope.bad ? SLEEP : BLUE); else piece(a[0], a[1] - .17, a[2], 0, BLUE); }
    if (air.y.x < 13 && !air.down) { const a = place(air.a), b = place(air.b), y = Math.max(0, air.y.x), k = clamp(1 - air.y.x / air.rest / .94), e = 1 - (1 - k) ** 2, m = a.map((v, i) => (v + b[i]) / 2 + (i === 1 ? y : 0)); a[1] += y; b[1] += y; whole(m, a, b, towards(b[0] - a[0], b[2] - a[2]), e, air.size); }
    /* the outline of the rectangle leaves the board and flies to its window. It stays there, so no line lies on the board */
    if (frame.fly > 0 && frame.window >= 0) {
      const [i, a, j, b] = [...frame.a, ...frame.b].map(o => o.x), e = swing(frame.fly), [x, h, w, v] = frame.ring.map(o => o.x), C = [[-1, -1], [1, -1], [1, 1], [-1, 1]].map(([r, c]) => { const p = [X((i + j) / 2) + r * (Math.abs(i - j) + 1) / 2, TOP + TOWER + .06, Z((a + b) / 2) + c * (Math.abs(a - b) + 1) / 2], q = onwall(x + r * w, h - c * v, WALL + out() + .03); return [mix(p[0], q[0], e), mix(p[1], q[1], e) + Math.sin(e * Math.PI) * .6, mix(p[2], q[2], e)]; });
      for (let n = 0; n < 4; n++) rod(C[n], C[(n + 1) % 4], mix(.05, .026, e) * clamp(frame.fly * 8), LINE);
    }
    if (cursor.on && !hidden(cursor.c)) { const p = place(cursor.c), u = .5, y = p[1] + .02, C = [[-u, -u], [u, -u], [u, u], [-u, u]].map(([e, g]) => [p[0] + e, y, p[2] + g]); for (let n = 0; n < 4; n++) rod(C[n], C[(n + 1) % 4], .045, BLUE); }
    /* the floor is the last one: what stands on it hides most of it */ T.addBox(0, -5, 0, 300, 5, 300, 0, GROUND);
  }
  /* the circle covers the whole window, and not only the stage */
  let stage = null, painter = null, dpr = 1, edge = 0; const R = () => { const y = -stage.getBoundingClientRect().top; return Math.max(...[[0, y], [now.W, y], [0, y + innerHeight], [now.W, y + innerHeight]].map(([a, b]) => Math.hypot(moon.x - a, moon.y - b))) + 4; }, radius = () => moon.p >= 1 ? 1e5 : R() * moon.p ** 1.5;
  function show() {
    const { W, H: HH, side } = now, c = {}; for (const k of ['x', 'y', 'z', 'side', 'high', 'far', 'u', 'v']) c[k] = V[k].x; lens.set(c, W, HH);
    /* on the way from one place to another the camera steps back as far as it takes for nothing to leave the stage */ let k = 1; const x = c.u * W, y = c.v * HH, l = side ? edge - 30 : 3; const L = hull(V.rows.x, V.cols.x, V.fold.x, V.tall.x); if (now.tide) for (const p of L.slice(0, 8)) if (p[1] > TOP) p[1] += SWELL * now.tide; for (const p of L) { const [a, b] = lens.see(p); k = Math.max(k, (a - x) / (W - 3 - x), (x - a) / (x - l), (b - y) / (HH - 3 - y), (y - b) / (y - 3)); } if (k > 1.0005) { c.far *= k; lens.set(c, W, HH); }
    /* the sun looks at as much as there is, so that a small board has shadows as sharp as a large one */ const m = V.rows.x, big = clamp((m - 2) / 12); compose(); painter.show(T, lens, { ...now.skin, sun: [.5, 1, .42], middle: [0, mix(.6, 2.6, big), mix(-.4, -1.6, big)], reach: mix(3.6, 12.4, big), moon: [moon.x, moon.y, radius(), moon.inside], dpr });
  }
  /* The words change exactly where the circle passes: while it is on its way there is a second copy of them in the other colours, and each copy is seen only on its
     side of the edge */
  const page = document.documentElement, story = document.querySelector('.house'), texts = [...story.querySelectorAll('.step')], bar = document.querySelector('.nav .wrap'); let veils = [], stiff = 0;
  function dusk() {
    const r = radius(); if (stiff && !--stiff) page.classList.remove('still');
    if (moon.p >= 1) { if (veils.length) { for (const v of veils) { v.copy.remove(); v.el.style.mask = v.el.style.webkitMask = ''; } veils = []; story.style.background = ''; } if (page.classList.contains('dusk') !== !!moon.inside) { page.classList.add('still'); stiff = 3; page.classList.toggle('dusk', !!moon.inside); } return stiff > 0; }
    const s = stage.getBoundingClientRect(), x = s.left + moon.x, y = s.top + moon.y, near = [...texts.map(e => e.firstElementChild), bar].filter(e => { const b = e.getBoundingClientRect(); return b.bottom > 0 && b.top < innerHeight; });
    for (const el of near) { let v = veils.find(v => v.el === el); if (!v) veils.push(v = { el, copy: null, text: '' }); if (v.text !== el.innerHTML) { v.text = el.innerHTML; const c = el.cloneNode(true); c.style.mask = c.style.webkitMask = ''; c.classList.add('veil', moon.inside ? 'night' : 'day'); c.inert = true; c.setAttribute('aria-hidden', 'true'); c.querySelectorAll('[id]').forEach(e => { e.removeAttribute('id'); }); c.querySelectorAll('[role=status]').forEach(e => { e.removeAttribute('role'); }); if (v.copy) v.copy.replaceWith(c); else el.after(c); v.copy = c; } }
    for (const v of veils) { const b = v.el.getBoundingClientRect(), a = x - b.left, d = y - b.top; Object.assign(v.copy.style, { left: v.el.offsetLeft + 'px', top: v.el.offsetTop + 'px', width: b.width + 'px', height: b.height + 'px', clipPath: `circle(${r}px at ${a}px ${d}px)` }); v.el.style.mask = v.el.style.webkitMask = `radial-gradient(circle at ${a}px ${d}px, transparent ${r - .5}px, #000 ${r + .5}px)`; }
    const o = story.getBoundingClientRect(), c = [now.skin.day, now.skin.night].map(L => `rgb(${L.slice(0, 3).map(v => Math.round(v * 255)).join()})`); if (!now.side) story.style.background = `radial-gradient(circle at ${x - o.left}px ${y - o.top}px, ${c[moon.inside]} ${r - .5}px, ${c[1 - moon.inside]} ${r + .5}px)`; return true;
  }

  /* ---- where the camera stands. A view: from which side and height, how far the house leans back, how tall its floors are, how large the board is, and how much of the free place it takes ---- */
  const TALL = { side: Math.PI / 2, high: 1.2, fold: .3, tall: .36 }, pad = () => parseFloat(getComputedStyle(texts[0]).paddingLeft) || 24;
  /* the outer corners of the board and of the house */
  const hull = (rows, cols, fold, tall) => { const L = [], e = rows / 2 + .15, g = cols / 2 + .15, z = -cols / 2 - .42; for (const x of [-e, e]) for (const y of [-g, g]) L.push([x, .1, y], [x, TOP + .35, y]); for (const d of [1, (rows - 1) / 2, rows - 1]) for (const s of [-1, 1]) L.push(onwall(s * ((rows - 1 - d) / 2 + .6) * (rows < 3 ? 1.75 : 1), foot(rows) + d * tall + (rows < 3 ? .3 : 0), WALL, fold, z)); return L; };
  /* the whole of it fits in the free part of the screen, whatever its form */
  let view = null, first = false; function look(v = view, start = first) {
    view = v; first = start; const { W, H: HH, side } = now; if (!W) return; const w = { rows: 14, cols: 4, room: 1, ...v }; if (!side && v.above) Object.assign(w, TALL); const { rows, cols, fold, tall } = w, L = hull(rows, cols, fold, tall), room = mix(w.room, 1, .75 * clamp((640 - Math.min(W, HH)) / 260)); edge = side ? Math.max(W * .4 + 24, pad() + Math.min(480, W * .4) + 40) : 14;
    let box = side ? [edge, 84, W - Math.max(24, pad() * .7), HH - 36] : [14, start ? 78 : 14, W - 14, HH - 14]; { const [a, b, c, d] = box, u = (c - a) * (1 - room) / 2, o = (d - b) * (1 - room) / 2; box = [a + u, b + o, c - u, d - o]; }
    const c = { x: 0, y: 1.5, z: -1, side: w.side, high: w.high, far: 40, u: .5, v: .5 }, l = new Theatre.Lens(), see = () => { l.set(c, W, HH); const P = L.map(p => l.see(p)), x = P.map(p => p[0]), y = P.map(p => p[1]); return [Math.min(...x), Math.min(...y), Math.max(...x), Math.max(...y)]; };
    for (let n = 0; n < 9; n++) { const b = see(); c.far *= Math.max((b[2] - b[0]) / (box[2] - box[0]), (b[3] - b[1]) / (box[3] - box[1])); } const b = see(); c.u += (box[0] + box[2] - b[0] - b[2]) / 2 / W; c.v += (box[1] + box[3] - b[1] - b[3]) / 2 / HH; Object.assign(aim, c, { fold, tall, rows, cols });
  }

  /* ---- light. Which windows are lit on a board, by their names ---- */
  function litOn(who) { const m = rowsOf(who), h = H[m], L = new Uint8Array(ALL); h.spread(who); for (let w = 1; w <= h.windows; w++) if (h.find(w) === 0) L[IDS[m][w - 1]] = 1; return L; }
  const total = L => { let k = 0; for (const v of L) k += v; return k; }, FULLY = new Uint8Array(ALL).fill(1);
  /* the windows go to their new state, each at its moment; and the night falls with the first dark one */
  function shine(L, when = null, { m = 14, sky = true, from = null, late = 0 } = {}) { let last = 0, soon = 1e9, dark = false; for (const w of IDS[m]) { if (open[w] !== L[w]) { open[w] = L[w]; wait[w] = when ? Math.max(0, when(w, L[w])) : 0; if (L[w]) last = Math.max(last, wait[w]); else soon = Math.min(soon, wait[w]); } if (!L[w]) dark = true; } for (let w = 0; w < ALL; w++) if (WIN[w].j >= m) open[w] = 1; if (sky) night(dark, from, (dark ? soon === 1e9 ? 0 : soon : last + .1) + late); wake(); return dark; }
  function night(on, from = null, late = 0) { on = +on; if (moon.want === on) return; moon.want = on; moon.wait = moon.p < 1 ? 0 : late; moon.from = from; }

  /* ---- what the story can ask for ---- */
  /* the squares go to another board. when(c): how long each of them waits */
  function lay(who, when = () => 0) { who.forEach((v, c) => { if (want[c] !== v) { want[c] = v; hold[c] = have[c] === v ? 0 : when(c); } }); wake(); }
  /* a piece falls on its square */
  function drop(c, v, from = 1.1) { want[c] = have[c] = v; fall.x[c] = calm.matches ? 0 : from; fall.v[c] = 0; if (half(v)) face[c] = looks(c); wake(); }
  /* light goes over a pair from now on, or no longer */
  const stir = (c, v, late = 0) => { will[c] = v ? 1 : 0; nap[c] = late; if (late <= 0) awake[c] = will[c]; }, stirAll = v => { awake.fill(v); will.fill(v); nap.fill(0); };
  const flash = (x, y, late = 0) => { const p = pulse[Math.min(x, y)]; p.t = -late * 1.9; p.way = x < y ? 1 : -1; wake(); };
  const raise = (L, k = RISE) => { mark.fill(0); for (const c of L) mark[c] = k; wake(); };
  /* lines: whether its window belongs to it */
  const frameAt = (x, y, lines = 1) => { const to = [x >> 2, x & 3, y >> 2, y & 3]; /* rows and columns keep their order on the way, so that two corners never cross */ if (frame.on) for (const k of [0, 1]) if ((to[k] - to[k + 2]) * (frame.to[k] - frame.to[k + 2]) < 0) [to[k], to[k + 2]] = [to[k + 2], to[k]]; if (!frame.on && frame.show <= 0) [...frame.a, ...frame.b].forEach((o, i) => { o.x = to[i]; o.v = 0; }); frame.on = 1; frame.lines = lines; frame.to = to; const w = windowOf(x, y); if (w >= 0) frame.window = w; wake(); }, unframe = () => { frame.on = 0; wake(); };
  const corners = w => [4 * WIN[w].i + WIN[w].a, 4 * WIN[w].j + WIN[w].b];
  /* a piece waits in the hand over a square; with -1 there is none. It comes from above, and keeps its place if it is there already */
  function offer(c, kind = hand.kind, late = 0) { if (c < 0) { hand.want = 0; hand.late = 0; return wake(); } if (kind !== hand.kind) hand.on = 0; hand.kind = kind; hand.c = c; hand.want = 1; hand.late = Math.max(hand.late, late); wake(); }
  const waits = () => [X(hand.c >> 2), TOP + mark[hand.c] + 1, Z(hand.c & 3)];
  /* how high the piece in the hand is over a square, and it is no longer there */
  const release = c => { const h = hand.on > .4 ? Math.max(.2, hand.at[1].x - high(c)) : 1.1; hand.on = 0; hand.want = 0; hand.late = 0; return h; };
  /* the pair of a square that is pointed at: both of its squares rise, and a spark goes from this half to the other. There is no line between them, because it would lie over other pieces */
  const link = c => { const d = c >= 0 && half(have[c]) ? have[c] : -1, p = d < 0 ? -1 : Math.min(c, d); if (p === over) return; if (over >= 0) pulse[over].t = 9; over = p; raise(d < 0 ? [] : [c, d], .34); if (d >= 0) flash(c, d, .1); };
  const cheer = (c, late = 0) => { gust.t = -late; gust.c = c; wake(); };

  /* ---- what is under the pointer. Rows and columns that are on their way out are not there any more ---- */
  const stays = c => (c >> 2) < aim.rows && (c & 3) < aim.cols;
  /* the square whose block is hit first. ok: which ones are possible; one of those is taken also from a little farther, as far as `slack` */
  function squareAt(x, y, ok = null, slack = .08) {
    const o = lens.eye, d = lens.ray(x, y); let best = -1, t = 1e9; for (let c = 0; c < N; c++) { if (hidden(c) || !stays(c)) continue; const p = place(c); let a = 0, b = 1e9; [[p[0] - .5, p[0] + .5], [BASE, p[1] + (have[c] === EMPTY ? 0 : .12)], [p[2] - .5, p[2] + .5]].forEach(([l, h], i) => { const u = (l - o[i]) / d[i], v = (h - o[i]) / d[i]; a = Math.max(a, Math.min(u, v)); b = Math.min(b, Math.max(u, v)); }); if (a <= b && a < t) { t = a; best = c; } }
    if (!ok || best >= 0 && ok(best)) return best; const q = lens.floor(x, y, TOP + .05); let e = slack; for (let c = 0; c < N; c++) if (!hidden(c) && stays(c) && ok(c)) { const p = place(c), u = Math.max(Math.abs(q[0] - p[0]), Math.abs(q[2] - p[2])) - .5; if (u < e) { e = u; best = c; } } return best;
  }
  function windowAt(x, y) {
    const f = V.fold.x, tall = V.tall.x, rows = Math.round(V.rows.x), n = [0, Math.cos(f), Math.sin(f)], o = onwall(0, 0, WALL), d = lens.ray(x, y), k = Theatre.dot(Theatre.sub(o, lens.eye), n) / Theatre.dot(d, n), p = [0, 1, 2].map(i => lens.eye[i] + d[i] * k), h = ((p[1] - o[1]) * Math.sin(f) - (p[2] - o[2]) * Math.cos(f) - foot()) / tall, m = p[0] + (V.rows.x - 1) / 2, e = Math.floor(h) + 1, i = Math.round(m - e / 2);
    /* untested: a place of the wall that is far from every window. Today there is none */
    if (h < 0 || e >= rows || i < 0 || i + e >= Math.min(rows, aim.rows)) return -1; let best = -1, near = .12; slot.forEach(([sx, w, a, b], k) => { if (w.x < .02) return; const q = Math.max(Math.abs(m - i - e / 2 - sx.x * wide()) - w.x * wide(), (Math.abs(h - e + 1 - (a.x + b.x) / 2) - (b.x - a.x) / 2) * tall); if (q < near) { near = q; best = k; } }); return best < 0 ? -1 : name(i, i + e, best);
  }

  /* ---- the loop: it runs while something moves and the stage is on the screen ---- */
  let raf = 0, near = false, was = 0, fine = 2, slow = 0, some = 0, sum = 0; function wake() { if (!raf && near && now.W) { was = 0; raf = requestAnimationFrame(tick); } }
  function tick(t) { raf = 0; const raw = was ? (t - was) / 1000 : 0, dt = Math.min(.05, raw); keepUp(raw); if (dpr !== sharp()) fit(); const more = move(dt) || now.pulling; show(); if (more && near) { was = t; if (!raf) raf = requestAnimationFrame(tick); } }
  /* A machine that cannot keep up for two times forty frames gets fewer pixels. Thirty even frames in a second are a battery that is spared, and no reason */
  function keepUp(raw) { if (!raw || raw > .25) { some = sum = 0; return; } sum += raw; if (++some < 40) return; const a = sum / some; some = sum = 0; slow = a > .0215 && a < .0315 || a > .036 ? slow + 1 : 0; if (slow > 1 && fine > 1.3) { slow = 0; fine -= .4; } }
  /* more points than about five million are not seen, and cost as much as all the others */
  const sharp = () => Math.min(devicePixelRatio, fine, Math.max(1.5, Math.sqrt(5.2e6 / (now.W * now.H || 1))));
  function fit() { const r = stage.getBoundingClientRect(); if (!r.width || !r.height) return; now.W = r.width; now.H = r.height; dpr = sharp(); now.side = innerWidth > 860 || innerHeight < 500; stage.width = Math.round(now.W * dpr); stage.height = Math.round(now.H * dpr); if (view) look(); }
  /* ready: called once, when the stage has a size */
  function start(canvas, ready) {
    painter = Theatre.open(canvas, 9); stage = painter.el; painter.back = () => wake(); dress(); Shell.onTheme(() => { dress(); wake(); }); new ResizeObserver(() => { const new_ = !now.W; now.settle = now.settle || new_; fit(); if (now.W) { if (new_) { now.settle = true; ready(); } move(0); show(); } wake(); }).observe(stage); new IntersectionObserver(L => { near = L[L.length - 1].isIntersecting; wake(); }).observe(stage); return stage;
  }
  root.View = { now, H, WIN, IDS, N, ALL, FULLY, RISE, TOP, V, aim, have, want, lift, fall, sea, gold, dim, mark, flap, open, wait, lean, awake, pulse, frame, hand, rope, air, gust, GUST, cursor, lens, T, half, rowsOf, windowOf, dist, around, place, high, onwall, pane, look, litOn, total, shine, lay, drop, stir, stirAll, flash, raise, frameAt, unframe, corners, offer, release, cheer, link, squareAt, windowAt, wake: () => wake(), start, get painter() { return painter; }, get over() { return over; } };
})(window);
