(function () {
  'use strict';
  const $ = s => document.querySelector(s), $$ = s => [...document.querySelectorAll(s)], F = Forms, { calm, words } = Shell, { P, TAU, clamp, mix, swing, follow, glide, label, rgb } = Flat;
  const RAD = Math.PI / 180, UP = Math.PI / 2, DOWN = -UP, win = (e, a, b) => swing((e - a) / (b - a)), turned = (p, a) => [p[0] * Math.cos(a) - p[1] * Math.sin(a), p[0] * Math.sin(a) + p[1] * Math.cos(a)];
  /* One movement goes through the whole page: s says where it is, from scene 0 to scene 7. Whatever is drawn follows from s, so it runs forwards and backwards
     and can turn round at any moment. On top of that comes what the hand does */
  const TIME = [1.55, .55, 1.75, 2.35, 2.75, 1.55, 1.15], LAST = TIME.length; let s = 0, goal = 0, pace = 0;
  /* Twice a thread waits for a hand to swing it: where in the movement it waits, where its swing ends, and by how many degrees it goes. Who does nothing sees it go by itself */
  const SWING = { 2: [.3, .7, 90], 4: [.44, .74, 60] }, PATIENCE = 2600; let hold = null, timer = 0, swung = null;

  /* ---- shapes. A square and its quarter have their corner at the origin; what hangs on the right side has its hook there and lies along the x axis ---- */
  const SQ = F.moved(F.SQUARE, -.5, -.5), SQT = F.table(SQ), QU = F.moved(F.QUARTER, -.5, -.5), PLATE = F.moved(F.SQUARE, 0, -.5), DISC = F.moved(F.DISC, 0, -.5), DT = F.table(DISC), LT = F.table(F.LIMIT);
  const BASE = { 2: [SQ, SQT], 3: [F.FINE.quarter, F.table(F.QUARTER)], 6: [F.FINE.limit, LT] };
  const HELD = { quarter: F.threads(F.table(F.QUARTER)), disc: F.threads(DT), limit: F.threads(LT) };

  /* a sheet that a thread of length r cuts while it swings around a pin: what is still whole, and what is loose behind the thread, one piece per range of angles */
  const slice = (V, pin, r, ranges, inside) => {
    const far = t => { const x = Math.cos(t), y = Math.sin(t); let m = 0; for (let i = 0; i < V.length; i++) { const a = V[i], b = V[(i + 1) % V.length], ex = b[0] - a[0], ey = b[1] - a[1], d = x * ey - y * ex; if (d > 1e-12) { const k = ((a[0] - pin[0]) * ey - (a[1] - pin[1]) * ex) / d, h = ((a[0] - pin[0]) * y - (a[1] - pin[1]) * x) / d; if (h > -1e-9 && h < 1 + 1e-9 && k > m) m = k; } } return m; };
    const at = (t, q) => [pin[0] + q * Math.cos(t), pin[1] + q * Math.sin(t)], A = V.map(p => Math.atan2(p[1] - pin[1], p[0] - pin[0])), list = (a, b) => { const L = [a, b]; for (const x of A) for (const y of [x, x + TAU]) if (y > a + 1e-6 && y < b - 1e-6) L.push(y); const n = Math.ceil((b - a) / (1.5 * RAD)); for (let i = 1; i < n; i++) L.push(a + (b - a) * i / n); return L.sort((x, y) => x - y); };
    const [from, to] = inside, keep = inside[2] ? [pin] : [], loose = []; let t = from;
    for (const [a, b] of ranges) { if (b - a < 1e-4) { loose.push([]); continue; } for (const x of a > t ? list(t, a) : [t]) keep.push(at(x, far(x))); const L = list(a, b); for (const x of L) keep.push(at(x, r)); loose.push([...L.map(x => at(x, Math.max(r, far(x)))), ...L.reverse().map(x => at(x, r))]); t = b; }
    if (to > t) for (const x of list(t, to)) keep.push(at(x, far(x))); return { keep, loose };
  };

  /* ---- the wheels of the first scene: each is as wide one way as any other, and none is round ---- */
  const GAP = 1.36, wheels = [t => .92 * Math.sign(Math.cos(3 * t + .4)), t => .55 * Math.cos(3 * t) + .75 * Math.cos(5 * t + 1), t => .95 * Math.sign(Math.cos(5 * t - .6)), t => .7 * Math.cos(3 * t + 2) - .6 * Math.cos(7 * t), t => .9 * Math.sign(Math.cos(7 * t)), t => .9 * Math.cos(3 * t - 1), t => .8 * Math.sign(Math.cos(3 * t + 1) + .6 * Math.cos(9 * t)), t => .9 * Math.sign(Math.cos(5 * t + 2)), t => .92 * Math.sign(Math.cos(3 * t - 2))].map((f, i) => { const r = new F.Round(f); return { r, B: r.B.slice(), slot: (i % 2 ? 1 : -1) * Math.ceil(i / 2) || 0, turn: i * 1.1 }; });
  const roll = { x: 0, v: 0, way: 1, held: null }, DRIFT = .22;
  /* ---- what the hand does elsewhere ---- */
  const spin = { a: 0, v: 0, held: null, up: 0 }, beam = { a: 0, v: 0 }, sway = [{ a: 0, v: 0 }, { a: 0, v: 0 }]; let work = null, falls = [], hover = null, slip = null, lift = 0, glow = 1;
  /* the round shape on the balance, which can be pulled out of shape like the wheels */
  const mine = { r: new F.Round(), B: new F.Round().B, x: 0 }, ROUND = mine.B.slice(); let knife = null;
  const push = [0, 0]; let pull = null, tug = null, near = null, mend = null, last = null, settle = true;
  /* the last scene: how often the tip has been sharpened, and how often the picture has been made ten times larger */
  const level = { cut: 0, cam: 0, n: 0, want: 0, t: 0, from: null, again: false };

  /* ---- where things stand ---- */
  let W = 0, H = 0, L = 0, side = true, cams = [], BAR = 12, FLOOR = 1, FALL = 7;
  function plan(w, h) {
    W = w; H = h; side = innerWidth > 860 || innerHeight < 500; const top = side ? 88 : 72, low = side ? 32 : 12, col = $('[data-s=thick]>div').getBoundingClientRect(), box = $('.bench').getBoundingClientRect(); L = side ? col.right - box.left + 48 : 0; const A = W - L, tall = H - top - low; BAR = Math.max(9, Math.min(16, Math.min(W, H) * .016));
    const q = $('[data-s=wheels]>div'), r = q.getBoundingClientRect(), end = side ? r.bottom - q.parentElement.getBoundingClientRect().top + (H < 500 ? 14 : 48) : top + 28, base = H - low - BAR, U = Math.max(56, Math.min(base - end - BAR, W / (side ? 3.1 : 2.1))), mid = top + tall / 2;
    const cam = (u, x, y0, y1, yc = mid) => ({ u, x, y: yc + (y0 + y1) / 2 * u }), stand = cam(Math.min((tall - 2 * BAR) / 1.6, A / 2.36), L + A * .42, 0, 1.55), hang = cam(Math.min(tall / 2.02, A / 3.5), L + A * .5, -.16, 1.86), one = cam(Math.min((tall - 2 * BAR) / 1.28, A / 1.6), L + A * .47, 0, 1.1);
    cams = [{ u: U, x: W / 2, y: side ? base : (end + base + U + BAR) / 2 }, stand, stand, stand, hang, hang, one, one];
    /* how far below the table the picture ends: what leaves goes at least as far, and what falls is there in time */ FLOOR = Math.max(...cams.slice(1).map(c => (H - c.y) / c.u)) + .2; FALL = Math.max(7, 3.2 * (FLOOR + 1.2));
  }
  const CAM = [[0, .55], [0, 1], [0, 1], [.05, .5], [0, 1], [.1, .65], [0, .5]];
  const camera = (k, e) => { const a = cams[k], b = cams[k + 1], q = win(e, ...CAM[k]); return { u: Math.exp(mix(Math.log(a.u), Math.log(b.u), q)), x: mix(a.x, b.x, q), y: mix(a.y, b.y, q) }; };

  /* ---- the picture at the moment s ---- */
  const YB = 1.62, HANG = .3, ARM = .93;
  /* a square that rolls on its corners and has the distance d still to go to the right: how far it is turned */
  const tumble = d => { const k = Math.floor(d); return k * UP + Math.acos(Math.max(-1, Math.min(1, (.5 - (d - k)) * Math.SQRT2))) - UP / 2; };
  /* where a hook was when its shape came off: what falls does not follow the beam any more */
  const off = [null, null], loosed = (i, h, t) => { if (t <= 0 || !off[i]) { off[i] = [h.x, h.y, h.s]; return h; } const k = Math.min(1, t / .12), o = off[i]; return { ...h, x: mix(h.x, o[0], k), y: mix(h.y, o[1], k), s: mix(h.s, o[2], k) }; };
  const fallen = (V, t, spin = 1, x = 0) => { if (t <= 0 || !V.length) return { V }; const c = F.middle(V), a = spin * t * 1.5, y = -FALL * t * t / 2; return { V: V.map(p => { const q = turned([p[0] - c[0], p[1] - c[1]], a); return [q[0] + c[0] + x * t, q[1] + c[1]]; }), y }; };
  const X0 = (c, x) => c.x + c.u * x;
  function model(dt) {
    const k = Math.min(LAST - 1, Math.floor(s)), e = s - k, cam = camera(k, e), O = { cam, items: [], lines: [], pins: [], notes: [], table: { y: 0, l: L, r: W + 60, off: 0 }, board: { y: 1, l: -.86, r: 1.12, a: 0, off: 0 }, post: 1, hold: 0 }, item = (V, x, y, a, c = 'blue', more) => { const q = { V, x, y, a, c, ...more }; O.items.push(q); return q; };
    const now = (e, a) => (e - a) * TIME[k];
    /* threads grow from their first end. T: threads as x y x y, from: which end stays */
    const weave = (T, q, grow = 1) => { if (grow > 0) O.lines.push({ T, on: q, grow }); };
    if (k === 0) {
      /* everything rolls off to the right, and the last in the row is a square: it lifts the board at each of its corners. The table and the board end where the square has passed */
      const first = cams[0], n = Math.ceil((W / first.u / 2 + .75) / GAP), way = Math.ceil(n * GAP), q = win(e, 0, .8), go = q * ((W - cams[1].x) / cams[1].u + 1 + (n - 1) * GAP), base = -roll.x; let end = null;
      for (const w of wheels) { if (e && w.slot <= -n) continue; const a = base + w.turn - go * 2, x = w.slot * GAP + go - w.r.ahead(DOWN - a), y = F.reach(w.B, DOWN - a); if (!end || x > end.x) end = { x, y, a, B: w.B }; if (Math.abs(X0(cam, x) - W / 2) - cam.u > W / 2) { w.x = 1e9; continue; } w.x = x; w.a = a; weave(F.threads(w.B, 20), item(null, x, y, a, 'blue', { B: w.B, wheel: w })); }
      if (e) {
        const x = -way * (1 - q), a = tumble(way * (1 - q)), y = F.reach(SQT, DOWN - a); item(SQ, x, y, a); /* its width is shown from its last turn on */ O.wide = x > -1 ? F.width(SQT, DOWN - a) : 1;
        /* the board lies on the square and on the last of the wheels, far out on the right */
        let z = 0; for (let i = 0; i < 5; i++) z = Math.asin((F.reach(SQT, UP + z - a) - F.reach(end.B, UP + z - end.a) + (y - end.y) * Math.cos(z)) / (x - end.x)); O.board.a = z; O.board.y = (F.reach(SQT, UP + z - a) - x * Math.sin(z) + y * Math.cos(z)) / Math.cos(z);
        const l = X0(cam, x - .86), d = L - l; O.board.lpx = Math.max(-60, l); O.table.l = Math.max(-60, L - (d + Math.hypot(d, 60)) / 2 * (1 - win(e, .6, 1)));
      } else { O.table.l = O.board.lpx = -60; }
      O.board.rpx = mix(W + 60, X0(cam, 1.12), win(e, .74, .96)); O.table.off = (go - roll.x) / 2; O.board.off = (go + roll.x) / 2; O.post = win(e, .78, 1); O.wheels = !e;
    }
    if (k === 1) {
      const a = spin.a, B = work && e > .7 ? F.mix(work.B, SQT, win(1 - e, 0, .3)) : SQT; O.main = item(null, 0, F.reach(B, DOWN - a), a, 'blue', { B }); O.board.y = F.width(B, DOWN - a); O.table.off = a * .56;
    }
    if (k === 2) {
      const heal = win(e, 0, .14), B = work ? F.mix(work.B, SQT, heal) : null, q = win(e, .3, .7) * 90, pin = [-.5, -.5], tip = win(e, .14, .3);
      if (q <= 0) O.main = B ? item(null, 0, .5, 0, 'blue', { B }) : item(SQ, 0, .5, 0); else { const c = slice(SQ, pin, 1, [[(90 - q) * RAD, UP]], [0, UP, 1]); O.main = item(q < 90 ? c.keep : QU, 0, .5, 0); const t = q < 90 ? 0 : now(e, .7), f = fallen(c.loose[0], t, -1, .35); item(f.V, 0, .5 + (f.y || 0), 0, 'sun'); if (e >= 1) O.items.pop(); }
      if (tip) { const a = (90 - q) * RAD; O.lines.push({ T: HELD.quarter.filter(t => { const g = Math.atan2(t[1], t[0]); return g > a; }), on: O.main, grow: 1, dx: -.5, dy: -.5 }); if (e < .98) { O.knife = { on: O.main, a: pin, b: [pin[0] + Math.cos(a) * tip, pin[1] + Math.sin(a) * tip], grip: q < 90 ? tip : 0 }; O.pins.push([O.main, pin]); } }
    }
    if (k === 3) {
      /* a thread comes down and takes the board. The quarter is pulled up by its corner, and turns so that it touches neither the board nor the table */
      const up = win(e, .1, .44), g = win(e, .02, .1), y = mix(1, YB, up), r = mix(1.12, ARM, up); O.post = 1 - win(e, 0, .1); O.board = { y, l: mix(-.86, -ARM, up), r, a: 0, off: 0 }; O.table.y = -FLOOR * win(e, .14, .34); O.wire = win(e, 0, .1); O.hold = win(e, .42, .52);
      const hl = hook(0, y, O.hold, -ARM), hr = hook(1, y, O.hold, ARM), X = mix(-.5, hl.x, up), Y = hl.y * up * up, a = -135 * RAD * up ** 3.2 + hl.s, left = O.left = item(F.QUARTER, X, Y, a); weave(HELD.quarter, left); if (!e) O.main = left; O.strings = [[mix(-.86, hl.ex, up), hl.ey, X, Y, g]];
      const deep = (1.4 + FLOOR) * (1 - win(e, .3, .5)), x = hr.x + r - ARM, yy = hr.y - deep, q = win(e, .52, .76) * 180, c = slice(PLATE, [.5, 0], .5, q > 90 ? [[0, UP], [UP, q * RAD], [Math.PI, 1.5 * Math.PI], [1.5 * Math.PI, (q + 180) * RAD]] : [[0, q * RAD], [Math.PI, Math.PI + q * RAD]], [0, TAU]);
      const right = O.right = q >= 180 ? hung(item, x, yy, DOWN + hr.s) : item(c.keep, x, yy, DOWN + hr.s); if (e > .3) O.strings.push([hr.ex + r - ARM, hr.ey, x, yy, 1]); let gold = 0; const t1 = .64, done = [q >= 90 ? now(e, t1) : 0, q >= 180 ? now(e, .76) : 0];
      c.loose.forEach((V, i) => { const second = q > 90 && i % 2 === 1, t = done[second ? 1 : 0]; if (!t) gold += F.area(V); if (V.length < 3) return; const w = V.map(p => turned(p, DOWN + hr.s)), side = Math.sign(F.middle(w)[0]), f = fallen(w, t, -side, side * 1.1); if (t < .95) item(f.V, x, yy + (f.y || 0), 0, 'sun'); });
      const grow = win(e, .46, .52); if (grow) { const m = [.5, 0], z = q * RAD, T = HELD.disc.filter(t => { const b = ((Math.atan2(t[1], t[0] - .5) % Math.PI) + Math.PI) % Math.PI; return b <= z; }); if (q < 180) weave(T, right); else weave(F.threads(mine.B, 20), right); if (q < 180 || e < .99 && !far(mine)) { if (q >= 180) m[0] = 0; O.knife = { on: right, a: [m[0] - Math.cos(z) * .5 * grow, -Math.sin(z) * .5 * grow], b: [m[0] + Math.cos(z) * .5 * grow, Math.sin(z) * .5 * grow] }; O.pins.push([right, m]); } }
      O.load = [Math.PI / 4, q >= 180 ? weigh() : F.area(c.keep) + gold]; if (e > .4) O.notes = [[left, O.load[0], win(e, .42, .52)], [right, O.load[1], win(e, .42, .52)]];
    }
    if (k === 4) {
      O.post = 0; O.table.y = -9; O.wire = 1; O.hold = 1; O.board = { y: YB, l: -ARM, r: ARM, a: 0, off: 0 }; const hl = hook(0, YB, 1, -ARM), hr = hook(1, YB, 1, ARM), left = O.left = item(F.QUARTER, hl.x, hl.y, -135 * RAD + hl.s); weave(HELD.quarter, left);
      /* the round shape comes off, and the thread goes down and brings up a hexagon */
      const free = now(e, .02), deep = (1.7 + FLOOR) * (e < .2 ? win(e, .08, .2) : 1 - win(e, .2, .34)), q = win(e, .44, .74) * 60, a = DOWN + hr.s, y = hr.y - deep; let right, load, seen = 1; O.strings = [[hl.ex, hl.ey, hl.x, hl.y, 1], [hr.ex, hr.ey, hr.x, y, 1]]; O.pullable = !e;
      if (e < .2) { const h = loosed(1, hr, free), z = Math.max(0, free); right = hung(item, h.x, h.y, DOWN + h.s); right.y -= FALL * z * z / 2; right.a -= z * .8; weave(F.threads(mine.B, 20), right); load = free > 0 ? 0 : weigh(); seen = 1 - win(e, 0, .02); if (free > .95) O.items.pop(); }
      else if (q <= 0) { right = item(F.HEXAGON, hr.x, y, a); seen = win(e, .3, .36); load = F.area(F.HEXAGON) * win(e, .2, .34); }
      else { const c = slice(F.HEXAGON, [0, 0], 1, [[-30 * RAD, (q - 30) * RAD]], [-60 * RAD, 60 * RAD, 1]), t = q < 60 ? 0 : now(e, .74); right = item(q < 60 ? c.keep : F.LIMIT, hr.x, hr.y, a); /* the number is away while the piece falls past it */ const past = now(e, .74); seen = 1 - win(past, -.14, 0) + win(past, .42, .6); const f = fallen(c.loose[0].map(p => turned(p, a)), t, .6); if (e < 1) item(f.V, hr.x, hr.y + (f.y || 0), 0, 'sun'); load = q < 60 ? F.area(F.HEXAGON) : F.BEST; weave(HELD.limit.filter(t => Math.atan2(t[0] > t[2] ? t[1] : t[3], Math.max(t[0], t[2])) <= (q - 29.7) * RAD), right); }
      O.right = right; const tip = win(e, .34, .44), z = (q - 30) * RAD; if (tip && e < .99) { O.knife = { on: right, a: [0, 0], b: [Math.cos(z) * tip, Math.sin(z) * tip], grip: q < 60 ? tip : 0 }; O.pins.push([right, [0, 0]]); } O.load = [Math.PI / 4, load]; O.notes = [[left, O.load[0], 1], [right, e < .2 ? weigh() : e < .74 ? F.area(F.HEXAGON) : F.BEST, seen]];
    }
    if (k === 5) {
      const down = win(e, .1, .64), y = mix(YB, 1, down); O.hold = 1 - win(e, 0, .3); O.post = 0; O.board = { y, l: mix(-ARM, -.62, down), r: mix(ARM, .72, down), a: 0, off: 0 }; /* the board hangs until it lies on the shape */ O.wire = 1 - win(e, .66, .82); const hl = hook(0, y, O.hold, -ARM), hr = hook(1, y, O.hold, ARM), t = now(e, .03), hq = loosed(0, hl, t);
      if (t < 1) { const p = [hq.x, hq.y], a = -135 * RAD + hq.s, z = Math.max(0, t), m = F.middle(F.QUARTER), c0 = turned(m, a), c1 = turned(m, a + .75 * z); O.left = item(F.QUARTER, p[0] + c0[0] - c1[0], p[1] + c0[1] - c1[1] - FALL * z * z / 2, a + .75 * z); weave(HELD.quarter, O.left); O.strings = [[hl.ex, hl.ey, hl.x, hl.y, 1 - win(e, .04, .2)]]; } else O.strings = [];
      const B = work && e > .85 ? F.mix(work.B, LT, win(1 - e, 0, .15)) : null, X = mix(hr.x, -.5, down), Y = mix(hr.y, .5, down), turn = mix(DOWN + hr.s, 0, win(e, .1, .6)), right = O.main = item(B ? null : F.LIMIT, X, Y, turn, 'blue', { B }), at = mix(hr.ex, -.5, down); /* the table comes up under the shape */ O.table.y = Y - F.reach(LT, DOWN - turn) - FLOOR * (1 - win(e, .2, .64)); weave(HELD.limit, right); O.strings.push([at, y + at * Math.tan(beam.a * O.hold), X, Y, 1 - win(e, .64, .76)]); O.gold = win(e, .7, 1); O.load = t > 0 ? [0, .1] : [Math.PI / 4, F.BEST]; const z = 1 - win(e, 0, .12); if (z) O.notes = t < 1 ? [[O.left, Math.PI / 4, z], [right, F.BEST, z]] : [];
    }
    if (k === 6) {
      /* the flat sides tilt by a hair, and the threads go with them: at every moment this is one of the shapes with nothing to spare */
      const h = win(e, .14, .8), z = level.cut, d = z > 0 ? 10 ** -z : Math.max(1e-6, h), C = F.close(60 - 6 * d, 2.4 * d), B = work && e < .14 ? F.mix(work.B, LT, win(e, 0, .13)) : null; O.post = 0; O.board = { y: B ? 1 : 2 * C.high, l: -.62, r: .72, a: 0, off: 0 };
      O.main = item(e ? C.V : F.LIMIT, -.5, O.board.y / 2, 0, 'blue', { B, tip: C }); if (B) O.main.V = null; weave(C.web.slice(0, 13), O.main); weave(C.web.slice(13), O.main, win(e, .2, .5)); O.gold = 1 - win(e, 0, .14); O.near = C; O.deep = e >= 1 ? level.cam : 0; O.tip = +(e > 0);
    }
    return O;
  }
  /* the round shape: the point it hangs from, its place under the hook, its weight, and whether a hand has changed it */
  const top = () => [(mine.B[F.N - 2] + mine.B[F.N]) / 2, (mine.B[F.N - 1] + mine.B[F.N + 1]) / 2], hung = (item, x, y, a) => { const p = turned(top(), a); return item(null, x - p[0], y - p[1], a, 'blue', { B: mine.B, wheel: mine }); };
  const weigh = () => far(mine) ? F.area(F.corners(mine.B)) : Math.PI / 4, far = w => { for (let i = 0; i < w.B.length; i += 7) if (Math.abs(w.B[i] - ROUND[i]) > 1e-4) return true; return false; };
  /* where the thread at an end of the beam lets its shape hang: the end of the beam, and the hook */
  function hook(i, y, hold, x) { const b = beam.a * hold, q = sway[i].a * hold, ex = x * Math.cos(b), ey = y + x * Math.sin(b); return { ex, ey, s: q, x: ex + HANG * Math.sin(q), y: ey - HANG * Math.cos(q) }; }

  /* once, for who has not touched anything: the edge of a wheel is pulled out, and one sees that it can be done */
  const show = { on: false, t: 0, w: wheels[0], i: 0, from: 0, to: 0 };
  function demo(dt) {
    /* untested: which wheels are there, and how round they are where it begins, is chance */
    if (s || pull || near || roll.held || calm.matches) { show.on = false; return true; } const was = show.t; show.t += dt; const u = swing((show.t - .35) / 1.1); if (!was) { const q = last && last.items.find(q => q.wheel === show.w); if (!q) { show.t = 0; return true; } let best = 1e9; for (let i = 0; i < F.N; i += 4) { const t = (i + .5) * F.STEP + q.a, d = Math.abs(Math.atan2(Math.sin(t + .5), Math.cos(t + .5))); if (d < best) { best = d; show.i = i; } } show.from = F.reach(show.w.B, (show.i + .5) * F.STEP); show.to = show.from > .52 ? .4 : .63; }
    if (u > 0 && u < 1) show.w.r.pull((show.i + .5) * F.STEP, mix(show.from, show.to, u)); if (show.t > 2) show.on = false; return true;
  }

  /* ---- the forces: the board of the first scene, the square under it, and the balance ---- */
  function move(dt, O) {
    let busy = false; const still = calm.matches;
    if (show.on) busy = demo(dt) || busy;
    if (goal !== 4 && far(mine) && !pull) mine.r = new F.Round();
    if (s < 1 || s > 3) { for (const w of s < 1 ? wheels : [mine]) { let far = 0; for (let i = 0; i < w.B.length; i++) { const d = w.r.B[i] - w.B[i]; if (d > 2e-5 || d < -2e-5) { far = 1; w.B[i] += d * (still ? 1 : 1 - Math.exp(-dt * 20)); } else w.B[i] = w.r.B[i]; } if (far) busy = true; } }
    if (s === 0) {
      if (roll.held) { const v = (roll.held.to - roll.x) * 16; roll.x += v * dt; roll.v = follow(roll.v, v, dt, 20); busy = busy || Math.abs(v) > .002; }
      else { const to = still || pull || near ? 0 : DRIFT * roll.way; roll.v = follow(roll.v, to, dt, pull || near ? 14 : 1.6, .0005); roll.x += roll.v * dt; busy = busy || !!roll.v; }
    }
    if (s >= 1 && s < 2) {
      /* the board presses on the square, and lays it on a side: there it is lowest */
      const near = Math.round(spin.a / UP) * UP;
      if (spin.held) { const to = spin.held.to; spin.v = (to - spin.a) * 18; spin.a += spin.v * dt; busy = busy || Math.abs(spin.v) > .002; }
      else if (still || goal !== 1) { if (spin.a !== near) { const o = { x: spin.a, v: spin.v }; busy = glide(o, near, dt, 12, .0005) || busy; spin.a = o.x; spin.v = o.v; } }
      else if (spin.a !== near || spin.v) { const d = spin.a - near, f = Math.cos(Math.abs(d)) - Math.sin(Math.abs(d)); spin.v += (-Math.sign(d) * f * 15 - spin.v * .8) * dt; const was = spin.a; spin.a += spin.v * dt; if (Math.sign(spin.a - near) !== Math.sign(was - near) && Math.abs(spin.v) < 3.4) { spin.v *= -.28; spin.a = near + Math.sign(spin.v) * 1e-4; if (Math.abs(spin.v) < .12) { spin.v = 0; spin.a = near; } } busy = true; }
    }
    if (O.hold > 0) {
      const to = O.load ? Math.max(-.3, Math.min(.3, (O.load[0] - O.load[1]) * 6.2)) + (tug ? tug.i ? -tug.y * .28 : tug.y * .28 : 0) : 0; if (still || settle) { beam.a = to; beam.v = 0; sway.forEach(q => { q.a = q.v = 0; }); }
      else for (let n = 0; n < 4; n++) { const h = dt / 4, acc = (to - beam.a) * 26 - beam.v * 2.6; beam.v += acc * h; beam.a += beam.v * h; sway.forEach((q, i) => { const pull = tug && tug.i === i ? (tug.x - q.a) * 90 - q.v * 14 : 0; q.v += (-q.a * 11 - q.v * 1.6 + (i ? 1 : -1) * beam.v * beam.v * .4 - acc * Math.sin(beam.a) * .5 + push[i] + pull) * h; q.a += q.v * h; }); }
      push[0] = push[1] = 0; if (Math.abs(to - beam.a) + Math.abs(beam.v) + Math.abs(sway[0].a) + Math.abs(sway[0].v) + Math.abs(sway[1].a) + Math.abs(sway[1].v) > .004 || tug) busy = !still || busy; else { beam.a = to; beam.v = 0; sway.forEach(q => { q.a = q.v = 0; }); }
    } else { beam.a = beam.v = 0; sway.forEach(q => { q.a = q.v = 0; }); }
    settle = false;     return busy;
  }

  /* ---- paint ---- */
  const tint = (a, b, k) => `rgb(${rgb(a, b, k).map(Math.round).join()})`;
  /* Who goes past several scenes does not see them one after the other: what was there goes away with the page, and the last one comes in */
  const shot = document.createElement('canvas'); let slide = null;
  function leap() { if (!stage.w || calm.matches) return; const el = stage.el; shot.width = el.width; shot.height = el.height; shot.getContext('2d').drawImage(el, 0, 0); slide = { t: 0, way: Math.sign(goal - s) }; s = goal; pace = 0; settle = true; hold = swung = slip = mend = hover = wish = null; falls = []; work = null; Object.assign(level, { cut: 0, cam: 0, n: 0, want: 0, t: 0, from: null, again: false }); }
  function draw(g, w, h, t, dt) {
    if (!slide) return paint(g, w, h, t, dt); slide.t += dt / .5; const p = Flat.out(slide.t); if (slide.t >= 1) { slide = null; return paint(g, w, h, t, dt); }
    g.drawImage(shot, 0, -slide.way * p * h, w, h); g.save(); g.translate(0, slide.way * (1 - p) * h); paint(g, w, h, t, dt); g.restore(); return true;
  }
  function paint(g, w, h, t, dt) {
    if (w !== W || h !== H || !cams.length) plan(w, h); let busy = step(dt); let O = model(dt); if (move(dt, O)) busy = true; const c = O.cam; O = model(0); if (cuts(O, dt)) busy = true; if (wish && scene() && !slip && !mend) { const f = wish; wish = null; f(); busy = true; } if (s === LAST && goal === LAST && sharpen(dt)) busy = true; const X = x => c.x + c.u * x, Y = y => c.y - c.u * y, line = Math.max(1, Math.min(2, c.u * .0042));
    last = O; if (s > 6) digits(); if (O.deep > 0) { zoom(g, O); return busy; }
    const path = q => { const C = Math.cos(q.a), S = Math.sin(q.a), x = X(q.x), y = Y(q.y), u = c.u; g.beginPath(); if (q.V) q.V.forEach((p, i) => { const px = x + u * (p[0] * C - p[1] * S), py = y - u * (p[0] * S + p[1] * C); i ? g.lineTo(px, py) : g.moveTo(px, py); }); else for (let i = 0, lx = 1e9, ly = 0; i < F.N; i++) { const a = q.B[2 * i], b = q.B[2 * i + 1]; if (Math.abs(a - lx) + Math.abs(b - ly) < 1e-7) continue; lx = a; ly = b; const px = x + u * (a * C - b * S), py = y - u * (a * S + b * C); i ? g.lineTo(px, py) : g.moveTo(px, py); } g.closePath(); }, at = (q, p) => { const r = turned(p, q.a); return [X(q.x + r[0]), Y(q.y + r[1])]; };
    /* the post with its marks, behind everything */
    if (O.post > 0) { const x = X(1.12), y1 = Y(0), y2 = Y(1.58 * O.post); g.fillStyle = P.ink; g.fillRect(x - 1.5, y2, 3, y1 - y2); for (let i = 1; i <= 15; i++) if (i / 10 < 1.58 * O.post) { const big = i % 5 === 0; g.fillRect(x, Y(i / 10) - 1, c.u * (big ? .07 : .04), 2); if (big) { g.fillStyle = P.ink; label(g, ['', '0.5', '1', '1.5'][i / 5], x + c.u * .07 + Math.max(16, c.u * .045), Y(i / 10), Math.max(13, c.u * .045), 600); } } }
    bar(g, O.table.l, O.table.r, Y(O.table.y) + BAR / 2, 0, O.table.off * c.u + c.x, c.u);
    if (O.strings) { g.strokeStyle = P.ink; g.lineWidth = line * 1.2; g.beginPath(); for (const [x0, y0, x1, y1, k] of O.strings) { g.moveTo(X(x0), Y(y0)); g.lineTo(X(mix(x0, x1, k)), Y(mix(y0, y1, k))); } g.stroke(); }
    if (O.wire > 0) { g.strokeStyle = P.ink; g.lineWidth = line * 1.2; const y = Y(O.board.y) - BAR; g.beginPath(); g.moveTo(X(0), -4); g.lineTo(X(0), mix(-4, y, O.wire)); g.stroke(); }
    if (O.tip > 0) sliver(g, O.near, p => at(O.main, p));
    const order = O.items.filter(q => q.c === 'blue').concat(O.items.filter(q => q.c !== 'blue')); for (const q of order) { g.fillStyle = P[q.c]; path(q); g.fill(); }
    if (O.gold * glow > 0) loose(g, O, at);
    for (const { T, on, grow, dx = 0, dy = 0 } of O.lines) { g.strokeStyle = tint('blue', 'paper', .62); g.lineWidth = line; g.beginPath(); for (const t of T) { const a = at(on, [t[0] + dx, t[1] + dy]), b = at(on, [t[2] + dx, t[3] + dy]); g.moveTo(a[0], a[1]); g.lineTo(mix(a[0], b[0], grow), mix(a[1], b[1], grow)); } g.stroke(); }
    /* the thread that joins the table and the board: it is as long as the wheel is wide, all the time */
    if (s < 1) for (const q of O.items) { if (!q.wheel) continue; const a = DOWN - q.a, i = Math.floor(((a % TAU + TAU) % TAU) / F.STEP), j = (i + F.N / 2) % F.N, A = at(q, [q.B[2 * i], q.B[2 * i + 1]]), B = at(q, [q.B[2 * j], q.B[2 * j + 1]]); g.strokeStyle = P.sun; g.lineWidth = line * 2.4; g.lineCap = 'round'; g.beginPath(); g.moveTo(A[0], A[1]); g.lineTo(B[0], B[1]); g.stroke(); g.lineCap = 'butt'; }
    desk(g, O, at, c); grip = null; let knob = 0;
    if (O.knife) { const a = at(O.knife.on, O.knife.a), b = at(O.knife.on, O.knife.b); g.strokeStyle = P.ink; g.lineWidth = line * 2; g.lineCap = 'round'; g.beginPath(); g.moveTo(a[0], a[1]); g.lineTo(b[0], b[1]); g.stroke(); g.lineCap = 'butt'; if (O.knife.grip) { grip = b; knob = O.knife.grip * (hold !== null || swung ? 1 : .55) * (swung ? 1.2 : 1); } } for (const [q, p] of O.pins) { const a = at(q, p); Flat.dot(g, a, Math.max(4, c.u * .016), P.ink); }
    { const b = O.board, y = Y(b.y) - BAR / 2, l = b.lpx ?? X(b.l), r = b.rpx ?? X(b.r); bar(g, l, r, y, O.hold ? -beam.a * O.hold : -b.a, b.off * c.u + c.x, c.u, X(0)); }
    /* what a hand holds is in front of everything */ if (knob) { Flat.dot(g, grip, 12 * knob, P.paper); Flat.dot(g, grip, 9 * knob, P.ink); }
    if (pull || near || show.on && show.t) { const q = pull || near || show, w = q.w, z = q === show ? swing(show.t / .3) * (1 - swing((show.t - 1.65) / .3)) : 1; if (w.x < 1e8 && (O.wheels || O.pullable)) { const it = O.items.find(i => i.wheel === w), p = it && at(it, [w.B[2 * q.i], w.B[2 * q.i + 1]]); if (p) { Flat.dot(g, p, (pull ? 11 : 9) * z, P.paper); Flat.dot(g, p, (pull ? 8 : 6) * z, P.ink); } } }
    /* the weight hangs under its shape */
    for (const [q, v, k] of O.notes) { if (k <= 0) continue; const C = Math.cos(q.a), S = Math.sin(q.a), z = Math.max(18, c.u * .1); let y = 1e9; if (q.V) for (const p of q.V) y = Math.min(y, p[0] * S + p[1] * C); else y = -F.reach(q.B, DOWN - q.a); g.globalAlpha = k; g.fillStyle = P.ink; label(g, v.toFixed(4), X(q === O.left ? -ARM : ARM), Y(q.y + y) + z * 1.15, z, 700); g.globalAlpha = 1; }
    tell(O); return busy;
  }
  const second = $('[data-s=thick]>div');
  /* the board and the table: a bar of ink with a notch at every quarter, so that one sees how it moves */
  function bar(g, l, r, y, a, off, u, cx = 0) {
    if (y < -60 || y > H + 60 || r <= l) return; g.save(); if (a) { g.translate(cx, y); g.rotate(a); g.translate(-cx, -y); } g.fillStyle = P.ink; g.fillRect(l, y - BAR / 2, r - l, BAR); g.fillStyle = tint('ink', 'paper', .55); const d = u / 4; for (let x = off + Math.ceil((l + 6 - off) / d) * d; x < r - 6; x += d) g.fillRect(x - 1, y - BAR * .22, 2, BAR * .44); g.restore();
  }
  /* the two corners that no thread holds */
  const CORNERS = [1, -1].map(k => { const a = [.5 / Math.sqrt(3), k * .5], z = .56, p = [a[0] * (1 - z), a[1] * (1 - z)], q = [a[0] + z / Math.sqrt(3), a[1]]; return F.cut(F.FINE.limit, p, [(p[1] - q[1]) * k, (q[0] - p[0]) * k]); });
  function loose(g, O, at) { for (const c of CORNERS) { if (work && !within(work.V, F.middle(c.fall))) continue; const y = c.fall.reduce((a, p) => Math.abs(p[1]) > Math.abs(a) ? p[1] : a, 0), m = [.5 / Math.sqrt(3), y], z = O.gold * glow; g.fillStyle = P.sun; g.beginPath(); c.fall.forEach((p, i) => { const q = at(O.main, [mix(m[0], p[0], z), mix(m[1], p[1], z)]); i ? g.lineTo(...q) : g.moveTo(...q); }); g.closePath(); g.fill(); } }
  /* ---- the cuts. Where a hand points, the piece that it would take comes a little loose: gold if it was to spare, red if the shape would get thinner ---- */
  const scene = () => s === goal && BASE[s] ? s : 0, sheet = () => work ? work.V : BASE[scene()][0];
  /* a stroke from one point to another cuts along its line: the smaller piece falls */
  function stroke() {
    const k = scene(), q = last && last.main; hover = null; if (!k || !q || slip || mend) return; const V = sheet(), a = local(q, ...knife.a), b = local(q, ...knife.b), d = Math.hypot(b[0] - a[0], b[1] - a[1]); let n = [(b[1] - a[1]) / d, (a[0] - b[0]) / d], c = F.cut(V, a, n); if (c.keep.length < 3 || c.fall.length < 3) return;
    if (F.area(c.fall) > F.area(c.keep)) { n = [-n[0], -n[1]]; c = F.cut(V, a, n); } const s = F.area(c.fall); if (s > F.LEAST) hover = F.judge(V, { ...c, n, s });
  }
  function point(x, y) {
    const k = scene(), q = last && last.main; hover = null; if (!k || !q || slip || mend) return; const c = last.cam, p = turned([(x - c.x) / c.u - q.x, (c.y - y) / c.u - q.y], -q.a), V = sheet(), m = F.middle(V), out = 16 / c.u;
    /* a hand that is just outside the edge means the edge */
    const inside = z => V.every((a, i) => { const b = V[(i + 1) % V.length]; return (b[0] - a[0]) * (z[1] - a[1]) - (b[1] - a[1]) * (z[0] - a[0]) >= -1e-12; }); let z = p; if (!inside(p)) { const d = Math.hypot(p[0] - m[0], p[1] - m[1]); z = null; for (let i = 1; i <= 8 && !z; i++) { const f = 1 - i / 8 * (out + .01) / d, w = [m[0] + (p[0] - m[0]) * f, m[1] + (p[1] - m[1]) * f]; if (inside(w)) z = w; } } if (!z) return;
    const cap = F.meant(V, z); if (cap && cap.s > F.LEAST && cap.s < .24) hover = F.judge(V, cap);
  }
  /* a number a little under 1, with as many digits as it takes to see that it is less */
  const less = w => { let d = 3; while (d < 8 && +w.toFixed(d) >= 1) d++; return w.toFixed(d); };
  const say = (...a) => { const e = $({ 2: '#said', 3: '#saidh', 6: '#said2' }[Math.round(s)] || '#said'); words(e, ...a); };
  function snip(cap = hover) {
    if (!cap || !scene() || slip) return; hover = null; lift = 0;
    if (cap.good) { work = { k: s, V: cap.keep, B: F.table(cap.keep) }; falls.push({ V: cap.fall, t: 0, way: cap.n[0] < 0 ? 1 : -1, n: cap.n }); const a = F.area(cap.keep); say(s === 6 && a < Math.PI / 4 ? 'That was to spare: still 1 thick. It weighs {0} now, less than the circle.' : 'That was to spare: still 1 thick. It weighs {0} now.', a.toFixed(3)); }
    else { const d = Math.PI / 2 - cap.thin.dir; slip = { ...cap, B: F.table(cap.keep), t: 0, by: d - Math.round(d / Math.PI) * Math.PI }; say('Too much: only {0} thick. It goes back.', less(cap.thin.w)); }
    stage.wake();
  }
  /* the button takes the largest piece that is to spare at a corner */
  function next() {
    if (!scene() || slip || mend) return; const V = sheet(), L = [], n = V.length, m = F.middle(V); if (!work && s === 6) L.push(...CORNERS.map(c => ({ ...c, n: [0, 1] })).slice(0, 1).map(c => { const a = c.fall, z = F.middle(a); return { ...c, n: [0, Math.sign(z[1])], s: F.area(a) }; }));
    if (!L.length) V.forEach((p, i) => { const a = V[(i + n - 1) % n], b = V[(i + 1) % n], z = Math.abs(Math.atan2((p[0] - a[0]) * (b[1] - p[1]) - (p[1] - a[1]) * (b[0] - p[0]), (p[0] - a[0]) * (b[0] - p[0]) + (p[1] - a[1]) * (b[1] - p[1]))); if (z < .2) return; for (const f of [.24, .12, .05]) { const c = F.meant(V, [p[0] + (m[0] - p[0]) * f, p[1] + (m[1] - p[1]) * f]); if (c && F.judge(V, c).good) { L.push(c); break; } } });
    const c = L.sort((a, b) => b.s - a.s)[0]; if (!c || c.s < F.LEAST) return say('Hardly anything is left to spare.'); snip({ ...c, thin: F.thin(c.keep), good: true });
  }
  /* a button that is pressed while the drawing is still on its way does its work when it is there */
  let wish = null; const soon = f => () => { if (s !== goal || slip || mend) wish = BASE[goal] ? f : null; else f(); stage.wake(); };
  function whole() { if (!work || !scene()) return; mend = { B: work.B, t: 0, to: BASE[s][1] }; work = null; falls = []; hover = null; say(''); stage.wake(); }
  const SLIP = [.3, .75, 1.75, 2.3];
  /* what the cuts change in the picture, before it is painted */
  function cuts(O, dt) {
    let busy = false; if (mend) { mend.t = calm.matches ? 1 : mend.t + dt / .45; if (mend.t >= 1) mend = null; busy = true; } const q = O.main;
    if (slip) { slip.t += dt; if (slip.t > SLIP[3]) slip = null; busy = true; } for (const f of falls) { f.t = calm.matches ? 9 : f.t + dt; busy = true; } falls = falls.filter(f => f.t < 1.1);
    const g = work ? 0 : 1; if (glow !== g) { glow = follow(glow, g, dt, 9, .01); busy = true; }
    const to = hover ? 1 : 0; if (lift !== to) { lift = hover ? follow(lift, 1, dt, 18, .01) : 0; busy = true; }
    if (!scene() || !q) return busy; if (mend) { q.V = null; q.B = F.mix(mend.B, mend.to, swing(mend.t)); } else if (work) { q.V = work.V; q.B = null; }
    if (slip) { const z = calm.matches ? +(slip.t < SLIP[2]) : slip.t < SLIP[2] ? win(slip.t, 0, SLIP[0]) : 1 - win(slip.t, SLIP[2] + .25, SLIP[3]), r = calm.matches ? z : slip.t < SLIP[2] ? win(slip.t, SLIP[0] * .6, SLIP[1]) : 1 - win(slip.t, SLIP[2], SLIP[3] - .1), a = slip.by * r; q.V = slip.keep; q.a = a; const m = F.middle(slip.keep), b = q.y, x0 = q.x + m[0], c = turned(m, a); q.x = x0 - c[0]; q.y = mix(b, F.reach(slip.B, DOWN - a), r); O.board.y = mix(1, q.y + F.reach(slip.B, UP - a), r); O.red = { V: slip.fall, n: slip.n, way: slip.n[0] < 0 ? 1 : -1, t: calm.matches ? 9 * z : slip.t < SLIP[2] ? slip.t : (SLIP[3] - slip.t) * 1.6 }; O.thin = [slip.thin.w, r]; /* the threads let go of a shape that is too thin */ for (const l of O.lines) l.grow *= 1 - r; }
    else if (hover) { q.V = hover.keep; q.B = null; O.cap = { V: hover.fall, n: hover.n, z: .014 * lift, c: hover.good ? 'sun' : 'red' }; }
    return busy;
  }
  function desk(g, O, at, c) {
    const fill = (V, f, col) => { g.fillStyle = P[col]; g.beginPath(); V.forEach((p, i) => { const q = f(p); i ? g.lineTo(q[0], q[1]) : g.moveTo(q[0], q[1]); }); g.closePath(); g.fill(); };
    if (O.cap) fill(O.cap.V, p => at(O.main, [p[0] + O.cap.n[0] * O.cap.z, p[1] + O.cap.n[1] * O.cap.z]), O.cap.c);
    if (scene() && O.main) for (const f of O.red ? [...falls, O.red] : falls) { const z = Math.min(1, f.t / .16), p = fallen(f.V, Math.max(0, f.t - .1), f.way, -f.way * .22); fill(p.V.map(q => [q[0] + f.n[0] * .03 * z, q[1] + f.n[1] * .03 * z]), q => { const w = at(O.main, q); return [w[0], w[1] - c.u * (p.y || 0)]; }, f === O.red ? 'red' : 'sun'); }
    if (knife && knife.long) { const [x0, y0] = knife.a, [x1, y1] = knife.b, d = Math.hypot(x1 - x0, y1 - y0); g.strokeStyle = P.ink; g.lineWidth = Math.max(1.5, c.u * .006); g.beginPath(); g.moveTo(x0, y0); g.lineTo(x1, y1); g.stroke(); Flat.dot(g, knife.a, 4, P.ink); Flat.dot(g, knife.b, 7, P.ink); }
    if (O.thin && O.thin[1] > 0) { g.globalAlpha = O.thin[1]; g.fillStyle = P.red; const z = Math.max(20, c.u * .1); label(g, less(O.thin[0]), c.x + c.u * (s === 6 ? .72 : .84), c.y - c.u * O.board.y + z * .9, z, 700); g.globalAlpha = 1; }
  }

  /* ---- the tip. Sharpened ten times, it is ten times smaller and has the same form: the picture can be made larger for ever ---- */
  const LAST_REAL = 6, tipOf = n => F.close(60 - 6 * 10 ** -n, 2.4 * 10 ** -n).tip;
  function zoom(g, O) {
    const skip = Math.max(0, Math.floor(level.cam) - LAST_REAL), cut = level.cut - skip, z = level.cam - skip, C = F.close(60 - 6 * 10 ** -cut, 2.4 * 10 ** -cut), A = W - L, tall = H - (side ? 120 : 84), R = Math.min(A * .34, tall * .4), q = O.main, c = O.cam, a = Math.floor(z), f = z - a, sc = n => n ? Math.log(R / tipOf(n)) : Math.log(c.u), k = Math.exp(mix(sc(a), sc(a + 1), f)), m = Math.min(1, z), m3 = m, X0 = mix(c.x + c.u * q.x, L + A * .43, m3), Y0 = mix(c.y - c.u * q.y, (side ? 88 : 72) + tall / 2, m3);
    const far = 60, lo = [-(X0 - (side ? L - 24 : 0)) / k, -(H - Y0 + far) / k], hi = [(W - X0 + far) / k, (Y0 + far) / k]; let V = C.V; for (const [p, n] of [[hi, [1, 0]], [hi, [0, 1]], [lo, [0, -1]]]) V = F.cut(V, p, n).keep;
    const px = p => [X0 + p[0] * k, Y0 - p[1] * k], line = Math.max(1, Math.min(2, c.u * .0042)), half = O.board.y / 2, y1 = Y0 - half * k - BAR / 2, y2 = Y0 + half * k + BAR / 2;
    bar(g, L, W + 60, y2, 0, 0, k); sliver(g, C, px); g.fillStyle = P.blue; g.beginPath(); V.forEach((p, i) => { const w = px(p); i ? g.lineTo(...w) : g.moveTo(...w); }); g.closePath(); g.fill();
    g.strokeStyle = tint('blue', 'paper', .62); g.lineWidth = line; g.beginPath(); for (const t of C.web) { const b = [t[0], t[1]], e = [t[2], t[3]], d = Math.hypot(e[0] - b[0], e[1] - b[1]), w = Math.min(1, 6000 / k / d); if (Math.abs(b[0]) * k > 9000 || Math.abs(b[1]) * k > 9000) continue; g.moveTo(...px(b)); g.lineTo(...px([mix(b[0], e[0], w), mix(b[1], e[1], w)])); } g.stroke();
    /* the ruler on both sides of the tip: a mark at every distance 1, 2, 5 times a power of ten */
    const ex = Math.cos(C.r), dir = [Math.sin(C.r), Math.cos(C.r)], nor = [-Math.cos(C.r), Math.sin(C.r)], b0 = [-C.tip * ex, C.tip * Math.sin(C.r)]; g.strokeStyle = g.fillStyle = P.ink; g.lineWidth = 2; g.globalAlpha = m; g.beginPath(); const marks = [];
    for (let j = 0; j < 14 + LAST_REAL; j++) for (const w of [1, 2, 5]) { const d = w * 10 ** -j, r = d * k; if (r < 18 || r > 4000 || d > .5) continue; const o = Math.min(1, (r - 18) / 40), l = (w === 1 ? 18 : 9) * o; for (const y of [1, -1]) { const p = px([b0[0] + dir[0] * d + nor[0] * 5 / k, (b0[1] + dir[1] * d + nor[1] * 5 / k) * y]); g.moveTo(...p); g.lineTo(p[0] + nor[0] * l, p[1] - nor[1] * l * y); if (w === 1 && y > 0) marks.push([p[0] + nor[0] * 30, p[1] - nor[1] * 30, j + skip, o]); } } g.stroke();
    for (const [x, y, j, o] of marks) if (y > 70 && x > L) { g.globalAlpha = m * o; const t = j ? '0.' + '0'.repeat(Math.min(j - 1, 11)) + '1' : '1'; g.font = '600 15px Schibsted, sans-serif'; g.textAlign = 'right'; g.textBaseline = 'middle'; g.fillText(t, x, y); } g.globalAlpha = 1; g.textAlign = 'left';
    bar(g, c.x - .62 * k, c.x + .72 * k, y1, 0, 0, k);
  }
  /* the sharp tip, in gold behind the shape: one sees of it what the blunt one has lost */
  function sliver(g, C, px) { const x = -C.tip / Math.cos(C.r), d = C.tip * Math.tan(C.r) + .02 * C.tip, a = Math.PI / 2 - C.r, y = d * Math.sin(a); g.fillStyle = P.sun; g.beginPath(); [[x, 0], [x + d * Math.cos(a), y], [x + d * Math.cos(a), -y]].forEach((p, i) => { const w = px(p); i ? g.lineTo(...w) : g.moveTo(...w); }); g.closePath(); g.fill(); }
  /* one press: the tip gets sharper, then the picture larger */
  const ONE = [.8, .62, 1.95];
  function sharpen(dt) {
    if (level.from) { level.t += dt / .8; const q = calm.matches ? 1 : swing(level.t); level.cut = mix(level.from[0], 0, q); level.cam = mix(level.from[1], 0, q); if (q === 1) { level.from = null; level.cut = level.cam = level.n = level.t = 0; level.want = level.again && goal === LAST ? 1 : 0; level.again = false; } return true; }
    if (level.want === level.n) return false; level.t += dt * (1 + .5 * (level.want - level.n - 1)); if (calm.matches) level.t = 9; level.cut = level.n + swing(level.t / ONE[0]); level.cam = level.n + swing((level.t - ONE[1]) / (ONE[2] - ONE[1])); if (level.t >= ONE[2]) { level.n++; level.t = 0; level.cut = level.cam = level.n; } return true;
  }
  /* (pi + sqrt 3) / 6 minus what is missing, with as many digits as are needed */
  const TOP = (31415926535897932384626433832795028841971693993751n + 17320508075688772935274463415058723669428052538103n) / 6n, area = n => { const m = Math.min(n, 5), d = (F.BEST - F.close(60 - 6 * 10 ** -m, 2.4 * 10 ** -m).area) * 10 ** (m - n), q = Math.floor(Math.log10(d)); return TOP - BigInt(Math.round(d / 10 ** q * 1e12)) * 10n ** BigInt(Math.max(0, 49 + q - 12)); };
  let shown = '', told = 0;
  function digits() {
    const n = Math.ceil(level.cut - 1e-9), d = Math.min(46, n + 6), a = area(level.cut).toString().padStart(49, '0').slice(0, d), b = TOP.toString().padStart(49, '0').slice(0, d), key = a + n + ' ' + level.n; if (key === shown) return; shown = key; let i = 0; while (i < d && a[i] === b[i]) i++;
    /* a long number is shown by its first and its last digits */
    const few = innerWidth <= 860, cut = d > (few ? 8 : 12) ? d - (few ? 5 : 8) : 0, f = x => cut ? '812…' + x.slice(cut) : x, same = cut ? Math.max(0, i - cut) + 4 : i, x = f(a); $('#got').textContent = x.slice(0, same); $('#got2').textContent = x.slice(same); $('#most').textContent = f(b); $('#wider').hidden = !level.n; const z = level.n; if (z !== told) { told = z; words($('#times'), z ? 'The tip is magnified {0} times. It looks the same as before.' : '', (10n ** BigInt(z)).toLocaleString('en-US')); $('#sharpen').disabled = z >= 30; }
  }
  function tell(O) { const w = $('[data-width]'); if (s > .3 && s < 2) { const v = (O.wide || O.board.y).toFixed(2); if (w.textContent !== v) w.textContent = v; } }

  /* ---- the scroll says which scene ---- */
  const back = y => .5 - Math.sin(Math.asin(1 - 2 * clamp(y)) / 3), waits = k => k + SWING[k][0];
  /* the thread is let go: it ends its swing alone */
  const release1 = () => { clearTimeout(timer); timer = 0; hold = null; stage.wake(); };
  /* The first scene is left while no words are in sight: from A on, where the title is above the wheels, to B, where the next words come up. Who scrolls down faster than
     the wheels roll takes them along, so that the column is empty for the words; who scrolls up fast finds the wheels at their place when the title comes */
  const CLEAR = .62; let A = 0, Z = 1; const gates = () => { const at = e => e.getBoundingClientRect(), y = steps[0].getBoundingClientRect().top; Z = at(second).top - y - H * 1.12; A = Math.min(Z - H * .3, Math.max(H * .08, at(steps[0].firstElementChild).bottom - y - cams[1].y + 1.5 * cams[1].u)); }, gone = () => clamp((scrollY - tops[0] - A) / (Z - A));
  function step(dt) {
    const was = s, busy = go(dt); if (!side || calm.matches || s >= 1 || !s && !goal || !tops.length) return busy; const k = gone() * (goal ? CLEAR : 1); if (goal ? s < k : s > k) s = follow(s, k, dt, 50); return busy || s !== was;
  }
  function go(dt) {
    if (swung) return false; if (hold !== null) { if (goal !== hold + 1) release1(); else { const to = waits(hold); if (calm.matches) s = to; if (s === to) { pace = 0; if (!timer) timer = setTimeout(release1, calm.matches ? 60 : PATIENCE); return false; } const was = s; pace = follow(pace, Math.sign(to - s) * (s > to ? 3 : 1), dt, 14); s += pace * dt / TIME[hold]; if ((to - was) * (to - s) <= 0) { s = to; pace = 0; } falls = []; hover = null; return true; } }
    if (work && Math.abs(s - work.k) >= 1) work = null; if (s === goal) { pace = 0; return false; } falls = []; slip = mend = null; if (!BASE[goal]) wish = null; if (level.from || level.cam || level.cut) { if (!level.from) { level.from = [level.cut, level.cam]; level.t = 0; } sharpen(dt); return true; } hover = null; const k = Math.min(LAST - 1, goal > s ? Math.floor(s) : Math.ceil(s) - 1), to = Math.sign(goal - s) * (1 + .9 * Math.max(0, Math.abs(goal - s) - 1)); if (calm.matches) { s = goal; return true; }
    pace = follow(pace, to, dt, 14); const was = s; s += pace * dt / TIME[Math.max(0, k)]; if ((goal - was) * (goal - s) <= 0) { s = goal; pace = 0; } if (Math.floor(was) !== Math.floor(s) || s === goal) crossed(was); return true;
  }
  function crossed() { if (s < 1.01) spin.a = spin.v = 0; }
  const NAMES = ['A board that lies on wheels that are not round. The arrow keys push it', 'A square between a table and a board. The arrow keys roll it', 'A square between a table and a board, to be cut', 'A quarter of a circle, woven with threads of length 1', 'A balance: a quarter of a circle and a circle, both 0.7854. The circle can be pulled out of shape', 'A balance: the quarter of a circle, 0.7854, and what a thread leaves of a hexagon, 0.8123', 'What the thread left of the hexagon, with two gold corners', 'A shape with a blunt tip, woven with threads of length 1'];
  const steps = $$('.step'); let tops = [], seen = 0, up = false;
  const measure = () => { tops = steps.map(e => e.getBoundingClientRect().top + scrollY); if (cams.length) gates(); look(); };
  let arriving = true; const settled = () => { arriving = false; }; for (const k of ['wheel', 'touchstart', 'pointerdown', 'keydown']) addEventListener(k, settled, { passive: true, once: true }); addEventListener('load', () => setTimeout(settled, 250), { once: true });
  function look() { const y = scrollY; if (y !== seen) up = y < seen; seen = y; let i = 0; while (i < tops.length - 1 && y >= tops[i + 1]) i++; const f = i < tops.length - 1 ? clamp((y - tops[i]) / (tops[i + 1] - tops[i])) : 0, at = i + f, was = goal; while (goal < LAST && (side && !goal ? !up && y - tops[0] > A || at > 1 : at > goal + .6)) goal++; while (goal > 0 && (side && goal === 1 ? up && y - tops[0] < Z || y - tops[0] <= A : at < goal - .6)) goal--; if (goal === was) return; stage.el.setAttribute('aria-label', NAMES[goal]); clearTimeout(timer); timer = 0; hold = swung = knife = null; if (arriving) { s = goal; settle = true; } else if (Math.abs(goal - s) > 1.3) leap(); else if (goal > s && SWING[goal - 1] && s <= waits(goal - 1)) hold = goal - 1; stage.wake(); }
  const stage = new Flat($('#bench'), draw, () => { plan(stage.w, stage.h); }); addEventListener('scroll', look, { passive: true }); new ResizeObserver(() => { if (stage.w) plan(stage.w, stage.h); measure(); stage.wake(); }).observe($('.steps')); addEventListener('resize', measure);

  /* ---- hands ---- */
  const el = stage.el, spot = e => { const r = el.getBoundingClientRect(); return [e.clientX - r.left, e.clientY - r.top]; }, local = (q, x, y) => { const c = last.cam; return turned([(x - c.x) / c.u - q.x, (c.y - y) / c.u - q.y], -q.a); };
  const within = (V, p) => V.every((a, i) => { const b = V[(i + 1) % V.length]; return (b[0] - a[0]) * (p[1] - a[1]) - (b[1] - a[1]) * (p[0] - a[0]) >= -1e-9; });
  /* the point on the edge of a wheel that a hand would take. untested: a hand that comes before the first drawing, and two wheels that are both within reach */
  const edge = (x, y) => { let best = null; if (!last || !last.wheels && !last.pullable) return null; for (const q of last.items) { if (!q.wheel) continue; const p = local(q, x, y), B = q.B; let d = 1e9, i = 0; for (let j = 0; j < F.N; j += 4) { const m = Math.hypot(B[2 * j] - p[0], B[2 * j + 1] - p[1]); if (m < d) { d = m; i = j; } } d *= last.cam.u; if (d < 30 && (!best || d < best.d)) best = { w: q.wheel, i, d }; } return best; };
  const band = y => last && last.wheels && y > last.cam.y - last.cam.u - BAR - 24, swinging = (x, y) => last && last.hold === 1 && s === goal ? [last.left, last.right].findIndex(q => q && within(q.V || F.corners(q.B), local(q, x, y))) : -1, body = (x, y) => last && last.main && within(last.main.V || F.corners(last.main.B), local(last.main, x, y));
  const held = (x, y) => grip && s < goal && (hold !== null && s === waits(hold)) && Math.hypot(x - grip[0], y - grip[1]) < 44;
  /* the thread follows the hand: its angle says where in the movement the picture is */
  function swingTo(x, y) { const k = swung.k, [a, b, all] = SWING[k], q = k === 2 ? last.main : last.right, p = local(q, x, y), pin = k === 2 ? [-.5, -.5] : [0, 0], w = Math.atan2(p[1] - pin[1], p[0] - pin[0]) / RAD, turn = k === 2 ? 90 - w : w + 30; if (turn > -60 && turn < all + 70) s = k + mix(a, b, back(turn / all)); /* all the way round: what is loose falls */ if (turn >= all && turn < all + 70) swung = null; }
  const face = c => { if (el.style.cursor !== c) el.style.cursor = c; };
  let down = null, grip = null;
  function over(x, y) {
    if (s === 0) { const was = near; near = edge(x, y); if ((was && was.i) !== (near && near.i) || !was !== !near) stage.wake(); return face(near ? 'grab' : band(y) ? 'ew-resize' : ''); }
    if (s === 1) return face(body(x, y) ? 'grab' : ''); if (held(x, y)) return face('grab'); if (last && last.pullable && s === goal) { const was = near; near = edge(x, y); if ((was && was.i) !== (near && near.i) || !was !== !near) stage.wake(); if (near) return face('grab'); } if (scene()) { point(x, y); stage.wake(); return face(hover ? 'pointer' : 'crosshair'); } face(swinging(x, y) >= 0 ? 'grab' : '');
  }
  el.addEventListener('pointerdown', e => {
    if (e.button) return; const [x, y] = spot(e); down = { x, y, id: e.pointerId }; el.setPointerCapture(e.pointerId);
    if (s === 0 && goal === 0) { near = edge(x, y); if (near) { const q = last.items.find(i => i.wheel === near.w); pull = { ...near, q }; near = null; roll.v = 0; } else if (band(y)) { roll.held = { from: roll.x, to: roll.x, way: y > last.cam.y - last.cam.u / 2 ? -2 : 2 }; } }
    else if (s === 1 && goal === 1) { if (body(x, y)) spin.held = { from: spin.a, to: spin.a }; }
    else if (held(x, y)) { swung = { k: hold }; clearTimeout(timer); timer = 0; hold = null; }
    else if (scene()) { point(x, y); knife = { a: [x, y], b: [x, y], long: false }; } else { near = last && last.pullable && s === goal ? edge(x, y) : null; if (near) { pull = { ...near }; near = null; } else { const i = swinging(x, y); if (i >= 0) tug = { i, x: sway[i].a, y: 0, from: sway[i].a }; } }
    if (pull || roll.held || spin.held || tug || swung) face('grabbing'); stage.wake();
  });
  el.addEventListener('pointermove', e => {
    const [x, y] = spot(e); if (!down) { if (e.pointerType === 'mouse' && Flat.moved()) over(x, y); return; }
    const u = last.cam.u; if (swung) { swingTo(x, y); return stage.wake(); }
    if (knife) { knife.b = [x, y]; if (knife.long || Math.hypot(x - knife.a[0], y - knife.a[1]) > 12) { knife.long = true; stroke(); } else point(x, y); return stage.wake(); }
    if (pull) { const q = last.items.find(i => i.wheel === pull.w); if (q) { const p = local(q, x, y), t = (pull.i + .5) * F.STEP; pull.w.r.pull(t, Math.max(.36, Math.min(.66, p[0] * Math.cos(t) + p[1] * Math.sin(t)))); } }
    else if (roll.held) roll.held.to = roll.held.from + roll.held.way * (x - down.x) / u; else if (spin.held) spin.held.to = spin.held.from - (x - down.x) / u / .56; else if (tug) { tug.x = Math.max(-.9, Math.min(.9, tug.from + (x - down.x) / u / (HANG + .6))); tug.y = Math.max(-1, Math.min(1, (y - down.y) / u / .5)); } stage.wake();
  });
  const release = e => {
    if (!down) return; down = null; if (roll.held) { if (Math.abs(roll.v) > .3) roll.way = Math.sign(roll.v); roll.v = Math.max(-7, Math.min(7, roll.v)); } if (e.type === 'pointerup' && scene() && hover) snip(); if (pull && pull.w === mine) lighter(); pull = roll.held = spin.held = tug = swung = knife = null; face(''); if (e.pointerType !== 'mouse') hover = null; else { const [x, y] = spot(e); over(x, y); } stage.wake();
  };
  el.addEventListener('pointerup', release); el.addEventListener('pointercancel', release); el.addEventListener('pointerleave', () => { if (!down) { near = hover = null; stage.wake(); } });
  el.addEventListener('keydown', e => { const d = { ArrowRight: 1, ArrowLeft: -1 }[e.key]; if (!d) return; if (s === 0) { e.preventDefault(); roll.way = d; roll.v = calm.matches ? 0 : d * 1.6; if (calm.matches) roll.x += d * .2; } else if (s === 1) { e.preventDefault(); if (calm.matches) spin.a -= d * UP; else spin.v = -d * 5.4; } stage.wake(); });
  /* the thread swings once more: it goes back to where it waits for a hand */
  const again = k => () => { if (goal !== k + 1 || slip || mend) return; if (hold === k && s === waits(k)) return release1(); work = null; say(''); hold = k; stage.wake(); };
  $('#swing').onclick = again(2); $('#swing2').onclick = again(4); $('#round').onclick = () => { mine.r = new F.Round(); words($('#saidt'), ''); stage.wake(); };
  const lighter = () => words($('#saidt'), 'It weighs {0} now, less than the circle.', F.area(F.corners(mine.r.B)).toFixed(4));
  for (const i of ['#snip', '#snip2']) $(i).onclick = soon(next); for (const i of ['#whole', '#whole2']) $(i).onclick = soon(whole);
  $('#sharpen').onclick = () => { if (goal !== LAST) return; if (level.from) level.again = true; else level.want = Math.min(30, Math.max(level.want, level.n) + 1); stage.wake(); }; $('#wider').onclick = () => { if (level.from) return; level.from = [level.cut, level.cam]; level.t = 0; level.want = -1; stage.wake(); };
  setTimeout(() => { if (s === 0 && !down && !near && stage.near) { show.on = true; stage.wake(); } }, 2600);
  /* where the tip is on the page. untested: only the tests ask for it */ const tip = () => [L + (W - L) * .43 - Math.min((W - L) * .34, (H - (side ? 120 : 84)) * .4), H / 2];
  digits(); window.__spare = { tip, mine, get waiting() { return hold !== null && s === waits(hold); }, get sliding() { return !!slide; }, get last() { return last; }, get work() { return work; }, get hover() { return hover; }, show, get s() { return s; }, roll, wheels, spin, beam, sway, level, stage, model };
})();
