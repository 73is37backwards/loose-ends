/* The stage of the board and its house. Everything on it knows where it has to be and goes there by itself. The story only says what it wants, so whoever goes
   past a scene quickly finds nothing half done: what is on its way changes its goal */
(function (root) {
  'use strict';
  const { clamp, mix, swing, glide, follow } = Flat, { EMPTY, DOT, House } = Light, { tip, along } = Theatre, { calm } = Shell;
  /* a window has the same name on every board: the two rows, and the two columns. A small board is two rows of a large one, with some columns that are not shown */
  const H = { 2: new House(2), 14: new House(14), 16: new House(16) }, name = (i, j, k) => (j * (j - 1) / 2 + i) * 6 + k, WIN = [], IDS = {}; for (const m of [16, 14, 2]) IDS[m] = H[m].list.map(w => { const id = name(w.i, w.j, w.k); WIN[id] = w; return id; });
  const N = 64, ALL = WIN.length, half = v => v >= 0, rowsOf = who => who.length / 4;

  /* ---- the measures: a square is 1 wide ---- */
  const TOP = .7, BASE = .42, SQ = .465, WALL = .17, PLINTH = .34, DEEP = 1.15, RISE = .22, TOWER = .5, STEP = .12, OUT = .34, SWELL = 1.2, GABLE = [[.72, 0, .3], [.36, .3, .56]], GROUND = 0, PAPER = 1, GOLD = 2, RED = 3, BLUE = 4, INK = 5, SHUT = 6, LINE = 7, SLEEP = 8;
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
  const PLACES = { 4: [[-.304, .127, 0, .5], [0, .127, 0, .5], [.304, .127, 0, .5], [-.304, .127, .5, 1], [0, .127, .5, 1], [.304, .127, .5, 1]], 3: [[-.304, .127, 0, 1], [.304, .127, 0, 1], [.44, 0, 0, 1], [0, .127, 0, 1], [.44, 0, 0, 1], [.44, 0, 0, 1]], 2: [[0, .431, 0, 1], [.44, 0, 0, 1], [.44, 0, 0, 1], [.2, 0, 0, 1], [.44, 0, 0, 1], [.44, 0, 0, 1]] };
  const at = (...L) => L.map(x => ({ x, v: 0 }));
  /* the rectangle that is shown, by two of its corners, and the ring that flies from it to its window; the piece in the hand; the loose half of a pair, and the first one; and the last piece while it is in the air */
  const frame = { on: 0, show: 0, a: at(3, 0), b: at(7, 2), to: [3, 0, 7, 2], fly: 0, lines: 1, ring: at(0, 1, .1, .1), window: -1 }, hand = { kind: DOT, on: 0, want: 0, late: 0, sky: false, at: at(0, 2, 0), c: 0 }, rope = { from: null, at: at(0, 0, 0), to: null, bad: false, h: 0, v: 0 }, air = { a: 0, b: 1, y: { x: 14, v: 0 }, to: 14, rest: 1.4, size: 1, down: false };
  const dark = { x: 0, want: 0, wait: 0 }, DUSK = 1.5, gust = { t: 9, c: 0 }, GUST = .075, cursor = { c: 0, on: false }; let over = -1;

  /* ---- how the stage changes. Nothing changes its size or its number while it is seen: it is a theatre with a floor that opens. The floors of a house go into each other like a telescope, and the board
     goes down through the ground; another one comes up in its place. A small house is a part of the large one: its squares and its windows are taken out before the rest goes, and stay in the air until the
     other board is there. up: how far the board is out of the ground, out: how far the house is pulled out, room: how much of it the camera already makes room for ---- */
  const LIVE = { get rows() { return V.rows.x; }, get cols() { return V.cols.x; }, get fold() { return V.fold.x; }, get tall() { return V.tall.x; }, up: 1, out: 1, room: 1, soon: 1, late: [0, 0], shut: false, have, lift: lift.x, sea: sea.x, fall: fall.x, gold, face, awake, glow, flap: flap.x, pop: pop.x, tiles: null, panes: null };
  let st = LIVE, gone = [], trip = null, flown = null; const relic = Array(N).fill(null), HOP = .95, LAND = 1.17, DOCK = 1.42, STAY = .3;
  const rise = s => 1 - (1 - s.up) ** 2, under = (s = st) => (rise(s) - 1) * DEEP;
  /* how far each floor is out of the one below, and where its lower edge is */
  const levels = s => { const n = s.rows - 1, k = [0], lo = [0, foot(s.rows)], all = 1 + STAY * (n - 1); for (let d = 1; d <= n; d++) { k[d] = 1 - (1 - clamp(s.out * all - STAY * (d - 1))) ** 2; lo[d + 1] = lo[d] + s.tall * k[d]; } return { k, lo }; };
  /* another board. cut: which squares of the large board are those of the small one */
  function change(rows, cols, cut) {
    const alive = !calm.matches && !now.settle && now.W, was = V.rows.x, tiles = new Map(), panes = new Map(), small = rows < 3; let old = null; if (alive) {
      old = { rows: was, cols: V.cols.x, fold: V.fold.x, tall: V.tall.x, up: LIVE.up, out: LIVE.out, room: LIVE.room, late: [.1, 0], t: 0, have: [...have], awake: awake.slice(), tiles: new Set(), panes: new Set() }; for (const [k, s] of [['lift', lift.x], ['sea', sea.x], ['fall', fall.x], ['gold', gold], ['face', face], ['glow', glow], ['flap', flap.x], ['pop', pop.x]]) old[k] = s.slice();
      if (cut && small !== was < 3) { const M = Object.entries(cut).map(([a, b]) => small ? [+a, b] : [b, +a]); for (const [c, d] of M) { tiles.set(c, { p: place(d), v: have[d], t: face[d], sleep: pairAt(d) >= 0 && !awake[pairAt(d)] }); old.tiles.add(d); } for (const [c, d] of M) for (const [e, g] of M) if (c >> 2 < e >> 2 && (c & 3) !== (e & 3)) { const w = windowOf(c, e), o = windowOf(d, g); if (PLACES[cols][WIN[w].k][1] && PLACES[V.cols.x][WIN[o].k][1]) { panes.set(w, { p: hang(o), lit: flap.x[o] }); old.panes.add(o); } } }
      gone.push(old); if (!air.down && air.y.x < 13) { const a = place(air.a), b = place(air.b); flown = { at: a.map((v, i) => (v + b[i]) / 2), y: air.y.x, v: 2, size: air.size, t: towards(b[0] - a[0], b[2] - a[2]) }; air.y.x = 14; air.y.v = 0; }
    }
    V.rows.x = rows; V.cols.x = cols; V.fold.x = aim.fold; V.tall.x = aim.tall; V.fold.v = 0; LIVE.shut = false; trip = tiles.size ? { t: 0, tiles, panes, down: new Set() } : null; for (const s of [lift, fall, sea]) { s.x.fill(0); s.v.fill(0); } pop.x.fill(0); pop.v.fill(0); relic.fill(null); now.raw = true;
    LIVE.up = LIVE.out = LIVE.room = alive ? 0 : 1; LIVE.late = was < 3 ? [.5, .85] : [.68, small ? 1.08 : .98]; LIVE.soon = LIVE.late[0];
  }
  /* the way of a square and of a window that go from one board to the other: up, over, and down when the place is there. A square lands later than the one before it */
  const way = (t, a, b, high, land) => { const u = swing(clamp((t - .24) / (HOP - .24))), h = high * swing(clamp(t / .34)) * (1 - clamp((t - land + .2) / .2) ** 2); return a.map((v, i) => mix(v, b[i], u) + (i === 1 ? h : 0)); }, nth = c => [...trip.tiles.keys()].indexOf(c) * .05;
  /* where a window hangs: its middle, half its size, and how far its wall leans */
  const hang = w => { const { i, j, k } = WIN[w], p = cell(k, st.tall); return { o: onwall(X((i + j) / 2) + p.x, p.h + (j - i - 1) * st.tall, WALL + .014), hx: p.hx, hy: p.hy, f: st.fold }; };
  /* where a window is on its way from one house to the other: it leaves the wall, rises a little and goes to its new place */
  const soar = (w, p) => { const b = hang(w), t = trip.t, u = swing(clamp((t - .3) / (DOCK - .42))), off = .55 * swing(clamp(t / .3)) * (1 - swing(clamp((t - DOCK) / .2))), f = mix(p.f, b.f, u); return { f, o: p.o.map((v, i) => mix(v, b.o[i], u) + (i === 1 ? off * Math.cos(f) + .9 * Math.sin(Math.PI * u) * .5 : i === 2 ? off * Math.sin(f) : 0)), x: mix(p.hx, b.hx, u), y: mix(p.hy, b.hy, u) }; };
  function turn(dt) {
    let busy = false; if (calm.matches || now.settle) { gone = []; trip = null; relic.fill(null); LIVE.up = LIVE.out = LIVE.room = 1; LIVE.shut = false; flown = null; V.tall.x = aim.tall; return false; }
    for (const s of gone) { busy = true; s.t += dt; if (s.t < s.late[0]) continue; if (s.out > 0) s.out = Math.max(0, s.out - dt / (s.rows < 3 ? .16 : .4)); if (s.out < .25) s.up = Math.max(0, s.up - dt / .28); if (!s.up) s.room = Math.max(0, s.room - dt / .45); } gone = gone.filter(s => s.room > 0); if (LIVE.room < 1) { busy = true; LIVE.room = Math.min(1, LIVE.room + dt / LIVE.soon); }
    /* the floors have another height from another side: then the house is folded, and pulled out again there */
    const L = LIVE; if (Math.abs(V.tall.x - aim.tall) > .001) { busy = true; if (L.out > 0) { L.shut = true; L.out = Math.max(0, L.out - dt / .42); } if (!L.out) { V.tall.x = aim.tall; L.shut = false; } }
    else if (L.up < 1 || L.out < 1) { busy = true; L.shut = false; L.late = L.late.map(t => t - dt); if (L.late[0] <= 0 && L.up < 1) { L.up = Math.min(1, L.up + dt / .42); if (L.up === 1) for (let c = 0; c < N; c++) if (!trip || !trip.tiles.has(c)) lift.v[c] -= .9 + (c * 7 % 5) * .12; } if (L.late[1] <= 0) L.out = Math.min(1, L.out + dt / (L.rows < 3 ? .3 : 1.05)); }
    if (trip) { busy = true; trip.t += dt; for (const c of trip.tiles.keys()) if (!trip.down.has(c) && trip.t - nth(c) >= LAND) { trip.down.add(c); knock(c, 5); } if (trip.t > DOCK + .5) trip = null; }
    if (flown) { busy = true; flown.v += 42 * dt; if ((flown.y += flown.v * dt) > 13) flown = null; }
    for (let c = 0; c < N; c++) if (relic[c]) { busy = true; if ((relic[c].k += dt / .2) >= 1) relic[c] = null; } return busy;
  }

  /* a row of springs at once */
  const spring = (s, i, to, dt, k, c, eps = .0015) => { if (calm.matches || now.settle) { s.x[i] = to; s.v[i] = 0; return false; } if (s.x[i] === to && !s.v[i]) return false; for (let n = 0; n < 2; n++) { s.v[i] += ((to - s.x[i]) * k - s.v[i] * c) * dt / 2; s.x[i] += s.v[i] * dt / 2; } if (Math.abs(to - s.x[i]) + Math.abs(s.v[i]) * .05 > eps) return true; s.x[i] = to; s.v[i] = 0; return false; };
  const go = (o, to, dt, rate, eps = .0008) => { if (now.settle) { o.x = to; o.v = 0; return false; } return glide(o, to, dt, rate, eps); }, all = (L, to, dt, rate) => { let busy = false; L.forEach((o, i) => { busy = go(o, to[i], dt, rate) || busy; }); return busy; };
  const line = (o, k, to, up, down) => { if (o[k] === to) return false; o[k] = calm.matches || now.settle ? to : to > o[k] ? Math.min(to, o[k] + up) : Math.max(to, o[k] - down); return true; };
  const pairAt = c => half(have[c]) && have[have[c]] === c ? Math.min(c, have[c]) : -1, hidden = c => st.rows <= (c >> 2) || st.cols <= (c & 3), towards = (dx, dz) => Math.atan2(-dz, dx), looks = c => towards((have[c] >> 2) - (c >> 2), (have[c] & 3) - (c & 3));
  const windowOf = (x, y, m = 16) => IDS[m][H[m].of[4 * m * x + y] - 1], dist = (w, c) => Math.hypot((WIN[w].i + WIN[w].j) / 2 - (c >> 2), (WIN[w].j - WIN[w].i) * .8 + 1);

  function move(dt) {
    let busy = turn(dt); const still = calm.matches || now.settle; now.clock += dt;
    for (const k in V) if (k === 'fold') busy = !(LIVE.shut && LIVE.out > .35) && go(V.fold, aim.fold, dt, 7, .0006) || busy; else if (!/rows|cols|tall/.test(k)) busy = go(V[k], aim[k], dt, trip || gone.length ? 3.6 : 4.2, k === 'far' ? .01 : .0006) || busy;
    /* the rectangle goes from place to place like a wave: a corner that is between two squares lifts both of them a little */
    const f = frame, /* not before its board is */ there = +(f.on && LIVE.up === 1 && !trip); busy = all([...f.a, ...f.b], f.to, dt, 15) || busy; const [fi, fa, fj, fb] = f.to, flat = fi === fj || fa === fb, high = TOWER * (1 - .5 * small()), [ri, ra] = f.a.map(o => o.x), [rj, rb] = f.b.map(o => o.x), i0 = Math.min(ri, rj), i1 = Math.max(ri, rj), a0 = Math.min(ra, rb), a1 = Math.max(ra, rb), bump = d => swing(clamp(1 - Math.abs(d))), tower = (i, a) => { if (!there || flat) return 0; const r = Math.max(bump(i - i0), bump(i - i1)), s = Math.max(bump(a - a0), bump(a - a1)); return Math.max(high * r * s, STEP * clamp(1 + Math.min(i - i0, i1 - i)) * clamp(1 + Math.min(a - a0, a1 - a))); }, pointed = there && f.fly > .6 && !flat ? windowOf(4 * fi + fa, 4 * fj + fb) : -1;
    for (let c = 0; c < N; c++) {
      const same = have[c] === want[c]; let to = Math.max(mark[c], tower(c >> 2, c & 3));
      /* what is no longer wanted goes down into its square, and what comes falls on it */ if (!same) { busy = true; if (still || hidden(c)) { have[c] = want[c]; gold[c] = have[c] === EMPTY ? 1 : 0; fall.x[c] = fall.v[c] = 0; if (half(have[c])) face[c] = looks(c); } else if (hold[c] > 0) hold[c] -= dt; else { const old = have[c] !== EMPTY; if (old) sink(c); have[c] = want[c]; fall.v[c] = 0; fall.x[c] = have[c] === EMPTY ? 0 : old ? 1.5 : .85; if (half(have[c])) face[c] = looks(c); } }
      busy = spring(lift, c, to, dt, 230, 21) || busy;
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
    busy = line(f, 'show', there, dt * 2.8, dt * 5) || busy; busy = line(f, 'fly', there && f.lines && !flat ? 1 : 0, f.show > .8 ? dt * 1.7 : 0, dt * 5) || busy; if (f.window >= 0) { const p = pane(f.window), s = 2.4 - 1.28 * small(), to = [p.x, p.h, p.hx * s + .04, p.hy * s + .04]; if (f.fly < .05) f.ring.forEach((o, i) => { o.x = to[i]; o.v = 0; }); else busy = all(f.ring, to, dt, 13) || busy; }
    if (hand.late > 0) { hand.late -= dt; busy = true; } else busy = line(hand, 'on', hand.want, dt * 5, dt * 7) || busy; if (hand.on > 0 || hand.want) { const p = waits(); if (hand.on <= .02) hand.at.forEach((o, i) => { o.x = p[i] + (i === 1 ? hand.sky ? 9 : .5 : 0); o.v = 0; }); else busy = all(hand.at, p, dt, hand.sky ? 6.5 : 20) || busy; if (hand.sky && hand.late <= 0) { if (hand.on > .02 && hand.at[1].x < p[1] + .05) hand.sky = false; else hand.on = hand.want; } }
    if (rope.from !== null) { if (rope.to) busy = all(rope.at, rope.to, dt, 24) || busy; if (rope.h > 0) { busy = true; rope.v -= 26 * dt; rope.h += rope.v * dt; if (still || rope.h <= 0) { rope.h = 0; knock(rope.from, -rope.v); } } }
    if (air.y.x !== air.to || air.y.v) { busy = true; if (still) { air.y.x = air.to; air.y.v = 0; } else if (air.to <= 0) { air.y.v -= 17 * dt; air.y.x += air.y.v * dt; if (air.y.x <= 0) { air.y.x = air.y.v = 0; now.landed(); } } else glide(air.y, air.to, dt, air.to > 2 ? 9 : 5.5); if (still && !air.to) now.landed(); }
    /* the sun goes down, and the moon comes up on the other side. If the day is called back halfway, the sun turns round */
    if (still) { dark.x = dark.want; dark.wait = 0; } else if (dark.wait > 0) { dark.wait -= dt; busy = true; } else busy = line(dark, 'x', dark.want, dt / DUSK, dt / DUSK) || busy;
    if (now.step(dt)) busy = true; if (dusk()) busy = true; now.settle = false; return busy;
  }
  const sink = c => { const p = pairAt(c); relic[c] = { k: 0, v: have[c], t: face[c], sleep: p >= 0 && !awake[p] }; };
  /* a piece that lands pushes its square down, and the ones around it a little */
  const around = c => { const i = c >> 2, a = c & 3, L = []; for (const [p, q] of [[-1, 0], [1, 0], [0, -1], [0, 1]]) { const j = i + p, b = a + q; if (j >= 0 && j < 16 && b >= 0 && b < 4) L.push(4 * j + b); } return L; }, knock = (c, hit) => { lift.v[c] -= hit * .62; for (const d of around(c)) lift.v[d] -= hit * .16; };

  /* ---- the picture ---- */
  const lens = new Theatre.Lens(), T = new Theatre.Troupe(), X = r => r - (st.rows - 1) / 2, Z = a => a - (st.cols - 1) / 2, /* what stands up on a board lies down before the board goes */ high = c => TOP + (st.lift[c] + st.sea[c]) * (st === LIVE ? rise(st) : st.out) + under(), flying = c => st === LIVE && trip && trip.tiles.has(c) && trip.t - nth(c) < LAND,
    place = c => { const p = [X(c >> 2), high(c), Z(c & 3)]; if (!flying(c)) return p; p[1] = TOP; return way(trip.t - nth(c), trip.tiles.get(c).p, p, 1, LAND); };
  /* a point of the wall: along the board, up from the hinge, and out of the wall */
  const hinge = () => -st.cols / 2 - .42, onwall = (x, h, d, f = st.fold, z = hinge()) => [x, .04 + under() + h * Math.sin(f) + d * Math.cos(f), z - h * Math.cos(f) + d * Math.sin(f)];
  /* how small the board is: a small house is as wide as its board, stands higher, and its window comes out less */
  const small = () => clamp(3 - st.rows), wide = () => 1 + .75 * small(), foot = (rows = st.rows) => PLINTH + .34 * clamp(3 - rows), out = () => OUT * (1 - .5 * small());
  /* one of the six places of a window in its brick, and a window */
  const cell = (k, tall) => { const u = wide(), [x, hx, a, b] = PLACES[st.cols][k], g = .066, s = .022, inner = tall - 2 * g, lo = g + a * inner + s * Math.min(1, a * 2), hi = g + b * inner - s * Math.min(1, (1 - b) * 2); return { x: x * u, h: foot() + (lo + hi) / 2, hx: hx * u, hy: (hi - lo) / 2 }; };
  const pane = (w, tall = V.tall.x) => { const { i, j, k } = WIN[w], c = cell(k, tall); return { x: X((i + j) / 2) + c.x, h: c.h + (j - i - 1) * tall, hx: c.hx, hy: c.hy }; };
  const rod = (a, b, r, c) => { const l = Math.hypot(b[0] - a[0], b[1] - a[1], b[2] - a[2]); if (l > 1e-4) T.addBox((a[0] + b[0]) / 2, (a[1] + b[1]) / 2, (a[2] + b[2]) / 2, l / 2 + r, r, r, 0, c, c, 0, 0, along(a, b)); };
  /* half of a pair looks at the angle t, and stands a little towards it, so that it lies in the middle of its square; k: how much of the spark it has */
  const piece = (x, y, z, t, c, k = 0, s = 1) => T.addHalf(x + Math.cos(t) * .115 * s, y + .085 * s, z - Math.sin(t) * .115 * s, .37 * s, .085 * s, .032 * s, t, c, GOLD, k);
  /* a whole pair is a disc that is cut in two. e: how far its halves are on their way to a and b */
  const whole = (m, a, b, t, e, s) => { for (const [p, u] of [[a, t], [b, t + Math.PI]]) piece(mix(m[0] - Math.cos(u) * .13 * s, p[0], e), mix(m[1], p[1], e), mix(m[2] + Math.sin(u) * .13 * s, p[2], e), u, BLUE, 0, mix(s, 1, e)); };
  /* how high a spark flies from one half to the other */
  const reach = (a, b) => .4 + .125 * Math.hypot(a[0] - b[0], a[2] - b[2]), top = c => { const p = place(c); p[1] += .17 + fall.x[c]; return p; };
  const pairOf = (a, b, c) => { const t = towards(b[0] - a[0], b[2] - a[2]); piece(a[0], a[1] - .17, a[2], t, c); piece(b[0], b[1] - .17, b[2], t + Math.PI, c); };
  /* one board with its house */
  function build(s) {
    if (!s.up && s !== LIVE) return; st = s; const { rows, cols, fold: f, tall, have, fall, flap, pop, face, gold, awake, glow } = s, q = tip(f - Math.PI / 2), dy = under(), { k: K, lo } = levels(s), live = s === LIVE; T.layer = 0; T.addBox(0, BASE / 2 + dy, 0, rows / 2 + .13, BASE / 2, cols / 2 + .13, .03, INK);
    T.layer = 1; T.addBox(...onwall(0, foot() / 2, 0), rows / 2 + .13, foot() / 2, WALL, .02, INK, INK, 0, 0, q);
    for (let d = 1; d < rows; d++) if (K[d] > 0) T.addBox(...onwall(0, lo[d] + tall * K[d] / 2, 0), ((rows - 1 - d) / 2 + .6) * wide(), tall * K[d] / 2 + .002, WALL, .012, INK, INK, 0, 0, q);
    if (small()) for (const [w, a, b] of GABLE) { const y = foot() + tall * (K[1] - 1), h = tall + b - Math.max(tall + a, tall * (1 - K[1])); if (h > 0) T.addBox(...onwall(0, y + tall + b - h / 2, 0), w, h / 2 + .002, WALL, .012, INK, INK, 0, 0, q); }
    T.layer = 2; const C = PLACES[cols].map((_, k) => cell(k, tall)), sf = Math.sin(f), cf = Math.cos(f), z0 = hinge(), come = out(), grow = 4 * (1 - .92 * small()); for (let w = 0; w < ALL; w++) { const W = WIN[w], p = C[W.k], e = W.j - W.i; if (W.j >= rows || !p.hx || !K[e]) continue; const free = live && trip && trip.panes.get(w); if (live ? free && trip.t < DOCK + .2 : s.panes.has(w)) continue; const z = pop[w], big = 1 + Math.max(0, z - .7) * grow, px = p.x + (W.i + W.j - rows + 1) / 2, d = WALL + .014 + z * come, r = flap[w] === 1 ? q : tip(f - Math.PI / 2 - (1 - flap[w]) * Math.PI); let ph = p.h - foot() + lo[e] + tall * (K[e] - 1), hy = p.hy; /* what is still in the floor below is not seen */ if (K[e] < 1) { const a = Math.max(ph - hy, lo[e]), b = ph + hy; if (b - a < .01) continue; ph = (a + b) / 2; hy = (b - a) / 2; } const y = .04 + dy + ph * sf + d * cf, zz = z0 - ph * cf + d * sf; T.addPane(px, y, zz, p.hx * big, hy * big, .011 + Math.max(0, z) * .02, GOLD, SHUT, r); /* a large window has bars, which turn with it */ if (p.hx > .2) { const o = [px, y, zz]; const e = .026 + Math.max(0, z) * .02; if (K[1] === 1) T.addBox(...o, p.hx * big, .024, e, 0, INK, INK, 0, 0, r); if (p.hx > .4) T.addBox(...o, .024, hy * big, e, 0, INK, INK, 0, 0, r); } }
    T.layer = 3; for (let c = 0; c < N; c++) {
      if (hidden(c) || !live && s.tiles.has(c)) continue; const [x, y, z] = place(c), v = have[c], h = flying(c) ? .14 : (y - BASE - dy) / 2, old = live && relic[c]; if (h <= 0) continue; T.addBox(x, y - h, z, SQ, h, SQ, Math.min(.045, h), PAPER, GOLD, gold[c], Theatre.TOP);
      const p = half(v) ? have[v] === c ? Math.min(c, v) : -1 : 0; if (v === DOT) T.addDisc(x, y + .1 + fall[c], z, .325, .1, .035, RED); else if (half(v)) piece(x, y + fall[c], z, face[c], p < 0 || awake[p] ? BLUE : SLEEP, glow[c]);
      if (old) { const u = y - .215 * old.k * old.k; if (old.v === DOT) T.addDisc(x, u + .1, z, .325, .1, .035, RED); else piece(x, u, z, old.t, old.sleep ? SLEEP : BLUE); }
    }
    st = LIVE;
  }
  function compose() {
    T.clear(); for (const s of gone) build(s); build(LIVE);
    /* the windows that go from one house to the other */ T.layer = 2; if (trip && trip.t < DOCK + .2) for (const [w, { p }] of trip.panes) { const { f, o, x, y } = soar(w, p), r = tip(f - Math.PI / 2 - (1 - flap.x[w]) * Math.PI); T.addPane(...o, x, y, .014, GOLD, SHUT, r); if (x > .2) T.addBox(...o, x, .024 * clamp((x - .2) / .1), .03, 0, INK, INK, 0, 0, r); if (x > .4) T.addBox(...o, .024 * clamp((x - .4) / .03), y, .03, 0, INK, INK, 0, 0, r); }
    T.layer = 4; for (let x = 0; x < N; x++) { const p = pulse[x]; if (!(p.t > 0 && p.t < 1)) continue; const a = top(x), b = top(have[x]), u = swing(p.way > 0 ? p.t : 1 - p.t); T.addDisc(mix(a[0], b[0], u), mix(a[1], b[1], u) + Math.sin(u * Math.PI) * reach(a, b) + .06, mix(a[2], b[2], u), .115, .05, .02, GOLD); }
    if (hand.on > 0) { const s = swing(hand.on), [x, y, z] = hand.at.map(o => o.x); if (hand.kind === DOT) T.addDisc(x, y + .1, z, .325 * s, .1 * s, .035 * s, RED); else whole([x, y, z], [x, y, z], [x, y, z], 0, 0, s); }
    if (rope.from !== null) { const a = top(rope.from); a[1] += rope.h; if (rope.to) pairOf(a, rope.at.map((o, i) => o.x + (i === 1 ? .17 : 0)), rope.bad ? SLEEP : BLUE); else piece(a[0], a[1] - .17, a[2], 0, BLUE); }
    if (air.y.x < 13 && !air.down) { const a = place(air.a), b = place(air.b), y = Math.max(0, air.y.x), k = clamp(1 - air.y.x / air.rest / .94), e = 1 - (1 - k) ** 2, m = a.map((v, i) => (v + b[i]) / 2 + (i === 1 ? y : 0)); a[1] += y; b[1] += y; whole(m, a, b, towards(b[0] - a[0], b[2] - a[2]), e, air.size); }
    if (flown) { const { at: [x, y, z], y: h, t, size } = flown, p = [x, y + h, z]; whole(p, p, p, t, 0, size); }
    /* the outline of the rectangle leaves the board and flies to its window. It stays there, so no line lies on the board */
    if (frame.fly > 0 && frame.window >= 0) {
      const [i, a, j, b] = [...frame.a, ...frame.b].map(o => o.x), e = swing(frame.fly), [x, h, w, v] = frame.ring.map(o => o.x), C = [[-1, -1], [1, -1], [1, 1], [-1, 1]].map(([r, c]) => { const p = [X((i + j) / 2) + r * (Math.abs(i - j) + 1) / 2, TOP + TOWER + .06, Z((a + b) / 2) + c * (Math.abs(a - b) + 1) / 2], q = onwall(x + r * w, h - c * v, WALL + out() + .03); return [mix(p[0], q[0], e), mix(p[1], q[1], e) + Math.sin(e * Math.PI) * .6, mix(p[2], q[2], e)]; });
      for (let n = 0; n < 4; n++) rod(C[n], C[(n + 1) % 4], mix(.05, .026, e) * clamp(frame.fly * 8), LINE);
    }
    if (cursor.on && !hidden(cursor.c)) { const p = place(cursor.c), u = .5, y = p[1] + .02, C = [[-u, -u], [u, -u], [u, u], [-u, u]].map(([e, g]) => [p[0] + e, y, p[2] + g]); for (let n = 0; n < 4; n++) rod(C[n], C[(n + 1) % 4], .045, BLUE); }
    /* the floor is the last one: what stands on it hides most of it */ T.addBox(0, -5, 0, 300, 5, 300, 0, GROUND);
  }
  /* where the sun or the moon stands, how much of it is there, how much of the colours is already that of the night, and the colour of the ground */
  function light() {
    const { x } = dark, u = Math.abs(2 * x - 1), high = mix(.3, .994, swing(clamp(u * 1.15))), way = mix(-.12, .7, u), beam = swing(clamp((u - .1) / .55)), late = swing(clamp((x - .4) / .3)), l = .3 + .7 * beam, { day, night, cool, deep } = now.skin, side = x < .5 ? 1 : -1;
    return { sun: [side * Math.cos(high) * Math.cos(way), Math.sin(high), Math.cos(high) * Math.sin(way)], beam, late, sky: [0, 1, 2].map(i => mix(day[i] * mix(cool[i], 1, l), night[i] * mix(deep[i], 1, l), late)) };
  }
  let stage = null, painter = null, dpr = 1, edge = 0;
  function show() {
    const { W, H: HH, side } = now, c = {}; for (const k of ['x', 'y', 'z', 'side', 'high', 'far', 'u', 'v']) c[k] = V[k].x; lens.set(c, W, HH);
    /* on the way from one place to another the camera steps back as far as it takes for nothing to leave the stage */ let k = 1; const x = c.u * W, y = c.v * HH, l = side ? edge - 30 : 3; const L = [...gone, LIVE].flatMap(outer); if (trip) for (const c of trip.tiles.keys()) { const p = place(c); for (const e of [-.5, .5]) L.push([p[0] + e, p[1], p[2] - .5], [p[0] + e, p[1], p[2] + .5]); } if (trip && trip.t < DOCK + .2) for (const [w, { p }] of trip.panes) { const { f, o, x, y } = soar(w, p); for (const i of [-x, x]) for (const j of [-y, y]) L.push([o[0] + i, o[1] + j * Math.sin(f), o[2] - j * Math.cos(f)]); } if (now.tide) for (const p of L.slice(0, 8)) if (p[1] > TOP) p[1] += SWELL * now.tide; for (const p of L) { const [a, b] = lens.see(p); k = Math.max(k, (a - x) / (W - 3 - x), (x - a) / (x - l), (b - y) / (HH - 3 - y), (y - b) / (y - 3)); } if (k > 1.0005) { c.far *= k; lens.set(c, W, HH); }
    /* the sun looks at as much as there is, so that a small board has shadows as sharp as a large one */ const big = gone.some(s => s.rows > 2) || V.rows.x > 2 ? 1 : 0; compose(); painter.show(T, lens, { ...now.skin, ...light(), middle: [0, mix(.6, 2.6, big), mix(-.4, -1.6, big)], reach: mix(3.6, 12.4, big), dpr });
  }
  /* The page has the colour of the ground, and its words change when the light has gone */
  const page = document.documentElement, story = document.querySelector('.house'), texts = [...story.querySelectorAll('.step')]; let stiff = 0;
  function dusk() {
    const { beam, late, sky } = light(), night = late > .4, away = dark.x > 0 && dark.x < 1; if (stiff && !--stiff) page.classList.remove('still'); if (page.classList.contains('dusk') !== night) { page.classList.add('still'); stiff = 3; page.classList.toggle('dusk', night); }
    if (away) story.style.setProperty('--sky', `rgb(${sky.map(v => Math.round(v * 255)).join()})`); else if (story.style.length) story.style.removeProperty('--sky'); return stiff > 0;
  }

  /* ---- where the camera stands. A view: from which side and height, how far the house leans back, how tall its floors are, how large the board is, and how much of the free place it takes ---- */
  const TALL = { side: Math.PI / 2, high: 1.2, fold: .3, tall: .36 }, pad = () => parseFloat(getComputedStyle(texts[0]).paddingLeft) || 24;
  /* the outer corners of the board and of the house */
  const hull = (rows, cols, fold, tall) => { const L = [], e = rows / 2 + .15, g = cols / 2 + .15, z = -cols / 2 - .42; for (const x of [-e, e]) for (const y of [-g, g]) L.push([x, .1, y], [x, TOP + .35, y]); for (const d of [1, (rows - 1) / 2, rows - 1]) for (const s of [-1, 1]) L.push(onwall(s * ((rows - 1 - d) / 2 + .6) * (rows < 3 ? 1.75 : 1), foot(rows) + d * tall + (rows < 3 ? .3 : 0), WALL, fold, z)); return L; };
  /* the same of a board that is on its way, as far as it is above the ground */
  const outer = s => { st = s; const { k, lo } = levels(s), y = Math.max(0, TOP + .35 + under()), e = s.rows / 2 + .15, g = s.cols / 2 + .15, L = [[-e, -g], [e, -g], [-e, g], [e, g]].flatMap(([x, z]) => [[x, Math.min(.1, y), z], [x, y, z]]); for (const d of new Set([1, Math.floor(s.rows / 2), s.rows - 1])) for (const n of [-1, 1]) { const p = onwall(n * ((s.rows - 1 - d) / 2 + .6) * wide(), lo[d] + k[d] * (s.tall + (s.rows < 3 ? .56 : 0)), WALL); p[1] = Math.max(0, p[1]); L.push(p); } st = LIVE; const u = swing(s.room); return u === 1 ? L : L.map(([x, h, z]) => [x * u, .4 + (h - .4) * u, z * u]); };
  /* the whole of it fits in the free part of the screen, whatever its form */
  let view = null, first = false; function look(v = view, start = first, cut = null) {
    view = v; first = start; const { W, H: HH, side } = now; if (!W) return; const w = { rows: 14, cols: 4, room: 1, ...v }; if (!side && v.above) Object.assign(w, TALL); const { rows, cols, fold, tall } = w, L = hull(rows, cols, fold, tall), room = mix(w.room, 1, .75 * clamp((640 - Math.min(W, HH)) / 260)); edge = side ? Math.max(W * .4 + 24, pad() + Math.min(480, W * .4) + 40) : 14;
    let box = side ? [edge, 84, W - Math.max(24, pad() * .7), HH - 36] : [14, start ? 78 : 14, W - 14, HH - 14]; { const [a, b, c, d] = box, u = (c - a) * (1 - room) / 2, o = (d - b) * (1 - room) / 2; box = [a + u, b + o, c - u, d - o]; }
    const c = { x: 0, y: 1.5, z: -1, side: w.side, high: w.high, far: 40, u: .5, v: .5 }, l = new Theatre.Lens(), see = () => { l.set(c, W, HH); const P = L.map(p => l.see(p)), x = P.map(p => p[0]), y = P.map(p => p[1]); return [Math.min(...x), Math.min(...y), Math.max(...x), Math.max(...y)]; };
    for (let n = 0; n < 9; n++) { const b = see(); c.far *= Math.max((b[2] - b[0]) / (box[2] - box[0]), (b[3] - b[1]) / (box[3] - box[1])); } const b = see(); c.u += (box[0] + box[2] - b[0] - b[2]) / 2 / W; c.v += (box[1] + box[3] - b[1] - b[3]) / 2 / HH; Object.assign(aim, c, { fold, tall, rows, cols }); if (V.rows.x !== rows || V.cols.x !== cols) change(rows, cols, cut);
  }

  /* ---- light. Which windows are lit on a board, by their names ---- */
  function litOn(who) { const m = rowsOf(who), h = H[m], L = new Uint8Array(ALL); h.spread(who); for (let w = 1; w <= h.windows; w++) if (h.find(w) === 0) L[IDS[m][w - 1]] = 1; return L; }
  const total = L => { let k = 0; for (const v of L) k += v; return k; }, FULLY = new Uint8Array(ALL).fill(1);
  /* the windows go to their new state, each at its moment; and the night falls with the first dark one */
  function shine(L, when = null, { m = 14, sky = true, late = 0 } = {}) { let last = 0, soon = 1e9, out = false; for (const w of IDS[m]) { if (open[w] !== L[w]) { open[w] = L[w]; wait[w] = when ? Math.max(0, when(w, L[w])) : 0; if (L[w]) last = Math.max(last, wait[w]); else soon = Math.min(soon, wait[w]); } if (!L[w]) out = true; } for (let w = 0; w < ALL; w++) if (WIN[w].j >= m) open[w] = 1; if (now.raw) for (const w of IDS[m]) { const o = trip && trip.panes.get(w); flap.v[w] = 0; flap.x[w] = o ? o.lit : L[w]; wait[w] = o ? DOCK + .2 : 0; } if (sky) night(out, (out ? soon === 1e9 ? 0 : soon : last + .1) + late + (now.raw ? .2 : 0)); wake(); return out; }
  function night(on, late = 0) { on = +on; if (dark.want === on) return; dark.want = on; dark.wait = dark.x > 0 && dark.x < 1 ? 0 : late; }

  /* ---- what the story can ask for ---- */
  /* the squares go to another board. when(c): how long each of them waits */
  function lay(who, when = () => 0) {
    /* on a board that has not come yet everything lies there already. Only the squares that are in the air still have what they had */
    if (now.raw) who.forEach((v, c) => { const o = trip && trip.tiles.get(c), kind = v => half(v) ? 0 : v, keep = o && kind(o.v) !== kind(v); want[c] = v; hold[c] = keep && o.v === EMPTY ? LAND + .1 + nth(c) : 0; have[c] = keep ? EMPTY : v; gold[c] = have[c] === EMPTY ? 1 : 0; if (half(v)) face[c] = o && !keep ? o.t : towards((v >> 2) - (c >> 2), (v & 3) - (c & 3)); if (keep && o.v !== EMPTY) { relic[c] = { k: -1.2, v: o.v, t: o.t, sleep: o.sleep }; hold[c] = LAND + .1 + nth(c); } });
    who.forEach((v, c) => { if (want[c] !== v) { want[c] = v; hold[c] = have[c] === v ? 0 : when(c); } }); wake(); }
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
  function offer(c, kind = hand.kind, late = 0) { if (now.raw && trip) late += LAND; if (c < 0) { hand.want = 0; hand.late = 0; return wake(); } if (kind !== hand.kind) hand.on = 0; hand.kind = kind; hand.c = c; hand.want = 1; hand.late = Math.max(hand.late, late); if (late > 0) hand.sky = true; wake(); }
  const waits = () => [X(hand.c >> 2), TOP + mark[hand.c] + 1 - .35 * small(), Z(hand.c & 3)];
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
    if (LIVE.out < 1) return -1; const f = V.fold.x, tall = V.tall.x, rows = V.rows.x, n = [0, Math.cos(f), Math.sin(f)], o = onwall(0, 0, WALL), d = lens.ray(x, y), k = Theatre.dot(Theatre.sub(o, lens.eye), n) / Theatre.dot(d, n), p = [0, 1, 2].map(i => lens.eye[i] + d[i] * k), h = ((p[1] - o[1]) * Math.sin(f) - (p[2] - o[2]) * Math.cos(f) - foot()) / tall, m = p[0] + (V.rows.x - 1) / 2, e = Math.floor(h) + 1, i = Math.round(m - e / 2);
    /* untested: a place of the wall that is far from every window. Today there is none */
    if (h < 0 || e >= rows || i < 0 || i + e >= Math.min(rows, aim.rows)) return -1; let best = -1, near = .12; PLACES[V.cols.x].forEach(([sx, w, a, b], k) => { if (!w) return; const q = Math.max(Math.abs(m - i - e / 2 - sx * wide()) - w * wide(), (Math.abs(h - e + 1 - (a + b) / 2) - (b - a) / 2) * tall); if (q < near) { near = q; best = k; } }); return best < 0 ? -1 : name(i, i + e, best);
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
  root.View = { now, H, WIN, IDS, N, ALL, FULLY, RISE, TOP, V, aim, have, want, lift, fall, sea, gold, dim, mark, flap, open, wait, lean, awake, pulse, frame, hand, rope, air, gust, GUST, cursor, lens, T, half, rowsOf, windowOf, dist, around, place, high, onwall, pane, look, litOn, total, shine, lay, drop, stir, stirAll, flash, raise, frameAt, unframe, corners, offer, release, cheer, link, squareAt, windowAt, wake: () => wake(), start, get painter() { return painter; }, get over() { return over; }, /* whether one board still gives way to another, or the house is not whole */ get changing() { return !!(gone.length || trip || flown || LIVE.up < 1 || LIVE.out < 1 || Math.abs(V.tall.x - aim.tall) > .001); } };
})(window);
