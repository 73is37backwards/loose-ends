/* Convex shapes as they are felt from outside: for each of 720 directions, the point that sticks out most that way. In this form a shape turns into another
   by going straight from point to point, and is convex all the way. Everything on the page of the board is computed here. */
(function (root) {
  'use strict';
  const N = 720, HALF = N / 2, TAU = Math.PI * 2, STEP = TAU / N, C = new Float64Array(N), S = new Float64Array(N), BEST = (Math.PI + Math.sqrt(3)) / 6;
  /* the directions lie between the round angles, so that none is square to a side of the shapes used here */
  for (let i = 0; i < N; i++) { C[i] = Math.cos((i + .5) * STEP); S[i] = Math.sin((i + .5) * STEP); }
  const cross = (a, b, c) => (b[0] - a[0]) * (c[1] - a[1]) - (b[1] - a[1]) * (c[0] - a[0]);

  /* the corners of a shape, once each, counterclockwise */
  const corners = B => { const V = []; for (let i = 0; i < N; i++) { const x = B[2 * i], y = B[2 * i + 1], p = V[V.length - 1]; if (!p || Math.abs(p[0] - x) + Math.abs(p[1] - y) > 1e-9) V.push([x, y]); } while (V.length > 1 && Math.abs(V[0][0] - V[V.length - 1][0]) + Math.abs(V[0][1] - V[V.length - 1][1]) <= 1e-9) V.pop(); return V; };
  /* and back: a corner is the farthest point for all the directions between those of its two sides */
  const table = V => {
    const B = new Float64Array(2 * N), n = V.length; let k = 0; for (let j = 1; j < n; j++) if (V[j][0] * C[0] + V[j][1] * S[0] > V[k][0] * C[0] + V[k][1] * S[0]) k = j;
    for (let i = 0; i < N; i++) { for (let m = 0; m < n; m++) { const q = V[(k + 1) % n]; if (q[0] * C[i] + q[1] * S[i] >= V[k][0] * C[i] + V[k][1] * S[i]) k = (k + 1) % n; else break; } B[2 * i] = V[k][0]; B[2 * i + 1] = V[k][1]; } return B;
  };
  const area = V => { let s = 0; for (let i = 0, n = V.length; i < n; i++) { const p = V[i], q = V[(i + 1) % n]; s += p[0] * q[1] - q[0] * p[1]; } return s / 2; };
  const middle = V => { let s = 0, x = 0, y = 0; for (let i = 0, n = V.length; i < n; i++) { const p = V[i], q = V[(i + 1) % n], k = p[0] * q[1] - q[0] * p[1]; s += k; x += (p[0] + q[0]) * k; y += (p[1] + q[1]) * k; } return [x / s / 3, y / s / 3]; };
  /* how far it reaches in the direction t, exactly: a side may begin between two of the 720 */
  const reach = (B, t) => { const x = Math.cos(t), y = Math.sin(t), i = Math.floor(((t % TAU + TAU) % TAU) / STEP) + N; let h = -1e9; for (let j = i - 1; j <= i + 1; j++) { const k = 2 * (j % N); h = Math.max(h, B[k] * x + B[k + 1] * y); } return h; };
  const width = (B, t) => reach(B, t) + reach(B, t + Math.PI);
  /* the least width, and the direction in which it is measured: it is always square to a side. The corner that is farthest from a side goes round with the sides */
  const thin = V => {
    const n = V.length; let best = 1e9, dir = 0, j = 1; for (let i = 0; i < n; i++) {
      const a = V[i], b = V[(i + 1) % n], L = Math.hypot(b[0] - a[0], b[1] - a[1]); /* too short to have a direction */ if (L < 1e-6) continue; if (j === i) j = (i + 1) % n;
      let w = cross(a, b, V[j]); for (let m = 0; m < n; m++) { const k = (j + 1) % n, d = cross(a, b, V[k]); if (d < w - 1e-13) break; j = k; if (d > w) w = d; } if (w / L < best) { best = w / L; dir = Math.atan2(a[0] - b[0], b[1] - a[1]); }
    } return { w: best, dir };
  };
  /* a straight cut: what is left of the shape, and what falls. n: the direction square to the cut, towards what falls */
  const cut = (V, p, n) => {
    const at = V.map(q => (q[0] - p[0]) * n[0] + (q[1] - p[1]) * n[1]), keep = [], fall = [];
    V.forEach((q, i) => { const j = (i + 1) % V.length, a = at[i], b = at[j]; if (a <= 0) keep.push(q); if (a >= 0) fall.push(q); if (a * b < 0) { const k = a / (a - b), m = [q[0] + (V[j][0] - q[0]) * k, q[1] + (V[j][1] - q[1]) * k]; keep.push(m); fall.push(m); } }); return { keep, fall };
  };
  /* the cut that a hand means at a point: the one that takes least. That point is then in the middle of the cut */
  const meant = (V, p) => {
    const ray = (x, y) => { let r = 1e9; for (let i = 0, n = V.length; i < n; i++) { const a = V[i], b = V[(i + 1) % n], ex = b[0] - a[0], ey = b[1] - a[1], d = x * ey - y * ex; if (d > 1e-12) { const k = ((a[0] - p[0]) * ey - (a[1] - p[1]) * ex) / d; if (k >= 0 && k < r) r = k; } } return r; };
    let best = null; const M = 72, f = i => { const t = i / M * TAU, x = Math.cos(t), y = Math.sin(t); return ray(-y, x) - ray(y, -x); }; let was = f(0);
    for (let i = 1; i <= M; i++) { const now = f(i); if (was < 0 !== now < 0 && Math.abs(was - now) < .7) { let a = i - 1, b = i, fa = was; for (let k = 0; k < 22; k++) { const c = (a + b) / 2, fc = f(c); if (fc < 0 === fa < 0) { a = c; fa = fc; } else b = c; } const t = (a + b) / 2 / M * TAU, n = [Math.cos(t), Math.sin(t)], c = cut(V, p, n), s = area(c.fall); if (c.fall.length > 2 && c.keep.length > 2 && (!best || s < best.s)) best = { ...c, n, s }; } was = now; }
    return best;
  };

  /* the shapes of the page */
  const arc = (x, y, r, a, b, n) => Array.from({ length: n + 1 }, (_, i) => { const t = a + (b - a) * i / n; return [x + r * Math.cos(t), y + r * Math.sin(t)]; }), k3 = 1 / Math.sqrt(3), D = Math.PI / 180;
  const SQUARE = [[0, 0], [1, 0], [1, 1], [0, 1]], QUARTER = [[0, 0], ...arc(0, 0, 1, 0, Math.PI / 2, 180)], DISC = arc(.5, .5, .5, 0, TAU, N).slice(1);
  /* a hexagon of width 1 with a corner at the origin, and what a thread of length 1 leaves of it when it swings around that corner */
  const HEXAGON = [[0, 0], [k3 / 2, -.5], [1.5 * k3, -.5], [2 * k3, 0], [1.5 * k3, .5], [k3 / 2, .5]], LIMIT = [[0, 0], [k3 / 2, -.5], ...arc(0, 0, 1, -30 * D, 30 * D, 120), [k3 / 2, .5]];

  /* A cut is to spare only if the shape stays exactly as thick as it was: a thin piece along a side takes very little, but it takes something. The arcs that are
     cut have so many corners that what they miss of the round ones is less than any piece that can be cut */
  const FINE = { quarter: [[0, 0], ...arc(0, 0, 1, 0, Math.PI / 2, 1440)], limit: [[0, 0], [k3 / 2, -.5], ...arc(0, 0, 1, -30 * D, 30 * D, 960), [k3 / 2, .5]] }, LEAST = 6e-4;
  const judge = (V, c) => { const t = thin(c.keep); return { ...c, thin: t, good: t.w >= thin(V).w - 1e-9 }; };

  /* The shapes with nothing to spare that come close to the limit (paper, section 4). In two gaps of g degrees, on both sides of a strip of s degrees, the
     width is more than 1; everywhere else it is 1. The origin is where the threads of the long arc cross, so that the tip is exact however small it is */
  const close = (g, s) => {
    g *= D; s *= D; const r = (Math.PI - 2 * g - s) / 2, T = Math.tan(g / 2), rho = T * (Math.cos(r) - Math.cos(r + g)) / Math.sin(r), tip = (1 - rho) / 2;
    /* clockwise and counterclockwise from the tip: its arc, a side, the short strip, and a side that ends where the long arc begins */
    const a = Math.PI - r, one = [-tip * Math.cos(r), tip * Math.sin(r)], x = [one[0] + T * Math.sin(a), one[1] - T * Math.cos(a)], y = [x[0] + (Math.cos(r + g) - Math.cos(r + g + s)) / 2, x[1] + (Math.sin(r + g) - Math.sin(r + g + s)) / 2], up = [...arc(0, 0, 1 - tip, 0, r, 90), ...arc(y[0] - Math.cos(r + g) / 2, y[1] - Math.sin(r + g) / 2, .5, r + g, r + g + s, 6), ...arc(0, 0, tip, a, Math.PI, 24)];
    /* its threads: a fan through the origin, and those of the strip, which join the corners that the limit leaves loose */
    const strip = arc(y[0] - Math.cos(r + g) / 2, y[1] - Math.sin(r + g) / 2, .5, r + g, r + g + s, 2), web = [...Array.from({ length: 13 }, (_, i) => { const t = r * (i / 6 - 1), c = Math.cos(t), z = Math.sin(t); return [-tip * c, -tip * z, (1 - tip) * c, (1 - tip) * z]; }), ...strip.map((p, i) => [...p, strip[2 - i][0], -strip[2 - i][1]])];
    const V = [...up.slice(1, -1), [-tip, 0], ...up.slice(1, -1).reverse().map(p => [p[0], -p[1]]), [1 - tip, 0]], bow = (R, w, n) => R * R * (w - n * Math.sin(w / n));
    /* the area is that of the corners and of the thin slices between them and the arcs */
    return { V, web, tip, r, high: Math.max(...V.map(p => p[1])), area: area(V) + bow(1 - tip, r, 90) + bow(.5, s, 6) + bow(tip, r, 24) };
  };
  /* A shape of the same width 1 all around is given by how much rounder it is on one side than on the opposite one: a number from -1 to 1 for each direction
     of half a turn, whose sum closes the outline. A hand that pulls changes it, and what is left is again such a shape */
  const G = new Float64Array(HALF * 2); /* what one direction does to the reach in another: only the odd waves, from the third on */ for (let i = 0; i < N; i++) { let s = 0; for (let k = 3; k < 90; k += 2) s += Math.cos(k * i * STEP) / (1 - k * k); G[i] = s * 2 / HALF; }
  class Round {
    constructor(f) { this.v = new Float64Array(HALF); if (f) for (let i = 0; i < HALF; i++) this.v[i] = f((i + .5) * STEP); this.close(); this.form(); }
    /* between -1 and 1, and closed: one after the other until both are true, which takes a few turns */
    close() {
      const v = this.v; for (let i = 0; i < HALF; i++) v[i] = Math.max(-1, Math.min(1, v[i])); for (let m = 0; m < 24; m++) {
        let a = 0, b = 0, cc = 0, cs = 0, ss = 0; for (let i = 0; i < HALF; i++) { a += v[i] * C[i]; b += v[i] * S[i]; } if (m && Math.abs(a) + Math.abs(b) < 1e-9) break;
        /* what is at its end already leaves the work to the others */
        for (let i = 0; i < HALF; i++) if (v[i] < 1 && v[i] > -1) { cc += C[i] * C[i]; cs += C[i] * S[i]; ss += S[i] * S[i]; } const d = cc * ss - cs * cs, all = d < 1e-3, p = all ? 2 * a / HALF : (a * ss - b * cs) / d, q = all ? 2 * b / HALF : (b * cc - a * cs) / d;
        for (let i = 0; i < HALF; i++) if (all || v[i] < 1 && v[i] > -1) { const x = v[i] - p * C[i] - q * S[i]; v[i] = x > 1 ? 1 : x < -1 ? -1 : x; }
      }
    }
    /* the outline is walked along: at each direction it advances by the radius there */
    form() {
      const B = this.B = this.B || new Float64Array(2 * N), v = this.v; let x = 0, y = 0, mx = 0, my = 0; for (let i = 0; i < N; i++) { const r = (1 + (i < HALF ? v[i] : -v[i - HALF])) / 2 * STEP / 2; x -= S[i] * r; y += C[i] * r; B[2 * i] = x; B[2 * i + 1] = y; x -= S[i] * r; y += C[i] * r; }
      /* its middle: where opposite reaches differ by no whole turn */ for (let i = 0; i < N; i++) { const h = B[2 * i] * C[i] + B[2 * i + 1] * S[i]; mx += h * C[i]; my += h * S[i]; } mx *= 2 / N; my *= 2 / N; for (let i = 0; i < N; i++) { B[2 * i] -= mx; B[2 * i + 1] -= my; }
      /* how far its middle runs ahead of its turning when it rolls */ const w = this.w = this.w || new Float64Array(N + 1); let s = 0, m = 0; for (let i = 0; i < N; i++) { w[i] = s; m += s; s += (B[2 * i] * C[i] + B[2 * i + 1] * S[i] - .5) * STEP; } for (let i = 0; i <= N; i++) w[i] = (i < N ? w[i] : s) - m / N;
    }
    ahead(t) { const i = ((t % TAU + TAU) % TAU) / STEP, k = Math.floor(i); return this.w[k] + (this.w[(k + 1)] - this.w[k]) * (i - k); }
    /* pulled at the direction t until it reaches as far as h, or as far as it goes */
    pull(t, h) {
      const v = this.v, at = Math.round(((t % TAU + TAU) % TAU) / STEP - .5) + N; for (let m = 0; m < 6; m++) { const i = at % N, now = this.B[2 * i] * C[i] + this.B[2 * i + 1] * S[i], miss = h - now; if (Math.abs(miss) < 4e-4) return; const k = Math.max(-.05, Math.min(.05, miss)) * 190; for (let j = 0; j < HALF; j++) v[j] += k * G[(at - j) % N] * HALF * .5; this.close(); this.form(); }
    }
  }

  /* the threads of length 1 that hold a shape: they join the points that touch the board and the table where the width is 1 and each touches with one point.
     They are evenly spread over each stretch of such directions, from its first to its last */
  const threads = (B, every = 10) => {
    const on = i => { const j = i + HALF; return Math.abs((B[2 * i] - B[2 * j]) * C[i] + (B[2 * i + 1] - B[2 * j + 1]) * S[i] - 1) < 4e-5; }, L = [], add = i => { const j = i + HALF; L.push([B[2 * i], B[2 * i + 1], B[2 * j], B[2 * j + 1], i]); };
    /* half a turn on, the same threads come again: a stretch may go on over the end */ let from = 0; while (from < HALF && on(from)) from++; if (from === HALF) { for (let i = 0; i < HALF; i += every) add(i); return L; }
    for (let i = from; i < from + HALF; i++) { if (!on(i % HALF)) continue; let k = i; while (on((k + 1) % HALF)) k++; const n = Math.max(1, Math.round((k - i) / every)); for (let m = 0; m <= n; m++) add(Math.round(i + (k - i) * m / n) % HALF); i = k; } return L;
  };
  const mix = (A, B, k, O = new Float64Array(2 * N)) => { for (let i = 0; i < 2 * N; i++) O[i] = A[i] + (B[i] - A[i]) * k; return O; };
  const moved = (V, x, y) => V.map(p => [p[0] + x, p[1] + y]);

  const api = { N, STEP, TAU, BEST, C, S, corners, table, area, middle, reach, width, thin, cut, meant, arc, SQUARE, QUARTER, DISC, HEXAGON, LIMIT, FINE, LEAST, judge, close, Round, threads, mix, moved };
  if (typeof module === 'object') module.exports = api; else root.Forms = api;
})(this);
