/* The mathematics of the board and its house: which windows are lit, in which order, which pairs can still be placed, how a board can be completed, and
   how many ways to move its squares have. A board of m rows has 4m squares; square number 4 * row + column. who[square] is EMPTY, DOT or the other square of
   its pair. Every rectangle has one window, and light spreads by the rules of the paper (section 2.3), with one symbol for each rectangle. */
(function (root) {
  'use strict';
  const EMPTY = -2, DOT = -1, KIND = [[0, 1], [1, 2], [2, 3], [0, 2], [0, 3], [1, 3]] /* the two columns of a rectangle, in the order of the six windows of a brick */;
  const mixed = (L, chance) => { for (let i = L.length - 1; i > 0; i--) { const j = Math.floor(chance() * (i + 1)); [L[i], L[j]] = [L[j], L[i]]; } return L; };

  class House {
    constructor(rows) {
      const m = this.rows = rows, n = this.squares = 4 * m, W = this.windows = m * (m - 1) * 3, kind = KIND.reduce((o, [a, b], k) => { o[a * 4 + b] = o[b * 4 + a] = k; return o; }, {}); this.list = [];
      /* the bricks lie in floors: on the lowest one are the pairs of rows that touch, on the highest one the first row with the last */
      const brick = []; let b = 0; for (let d = 1; d < m; d++) for (let i = 0; i + d < m; i++, b++) { brick[i * m + i + d] = brick[(i + d) * m + i] = b; KIND.forEach(([p, q], k) => this.list.push({ i, j: i + d, a: p, b: q, k, floor: d - 1, at: i })); }
      /* the window that belongs to two squares, plus one; 0 if they are on one line */
      this.of = new Int16Array(n * n); this.corner = Array.from({ length: n }, () => []); for (let x = 0; x < n; x++) for (let y = 0; y < n; y++) { const i = x >> 2, j = y >> 2, p = x & 3, q = y & 3; if (i !== j && p !== q) { const w = brick[i * m + j] * 6 + kind[p * 4 + q]; this.of[x * n + y] = w + 1; this.corner[x].push(w + 1); } }
      this.up = new Int16Array(W + 1); this.X = new Int16Array(n); this.Y = new Int16Array(n); this.wake = new Uint8Array(n);
    }
    find(x) { const up = this.up; while (up[x] !== x) x = up[x] = up[up[x]]; return x; }
    /* Light, as fast as possible. Windows that are lit or dark together are in one heap, and heap 0 is lit. An awake pair joins, for every other piece, the
       windows that it makes with the two halves */
    spread(who) {
      const { of, up, X, Y, wake, squares: n } = this; let p = 0; for (let i = up.length - 1; i >= 0; i--) up[i] = i;
      for (let c = 0; c < n; c++) if (who[c] === EMPTY) for (const w of this.corner[c]) up[w] = 0; else if (who[c] > c) { X[p] = c; Y[p] = who[c]; wake[p++] = 0; }
      for (let k = 0; k < p; k++) { const x = X[k], y = Y[k], w = of[x * n + y]; if (w && who[(x & ~3) | (y & 3)] === ((y & ~3) | (x & 3))) up[w] = 0; }
      for (let more = true; more;) { more = false; for (let k = 0; k < p; k++) if (!wake[k] && this.find(of[X[k] * n + Y[k]]) === 0) { wake[k] = 1; more = true; const x = X[k] * n, y = Y[k] * n; for (let z = 0; z < n; z++) if (who[z] !== EMPTY) { const r = this.find(of[x + z]), s = this.find(of[y + z]); if (r) up[r] = s; else up[s] = r; } } }
      return p;
    }
    /* how many windows are lit */
    lit(who) { this.spread(who); let k = 0; for (let w = this.windows; w > 0; w--) if (this.find(w) === 0) k++; return k; }
    all(who) { const p = this.spread(who); for (let k = 0; k < p; k++) if (!this.wake[k]) return false; for (let w = this.windows; w > 0; w--) if (this.find(w) !== 0) return false; return true; }
    dark(who) { this.spread(who); const L = []; for (let w = 1; w <= this.windows; w++) if (this.find(w) !== 0) L.push(w - 1); return L; }

    /* The same light step by step: first the lamps and the pairs that cross, then in every step whatever follows from what was lit before it. when[w]: the
       step, or -1; from[w]: the window it came from, the square that stays and the two halves that the corner crosses; woke[square]: when a pair wakes up */
    steps(who) {
      const { of, squares: n, windows: W } = this, when = new Int16Array(W + 1).fill(-1), from = [], woke = new Int16Array(n).fill(-1), counts = []; when[0] = 0; for (let c = 0; c < n; c++) if (who[c] === EMPTY) for (const w of this.corner[c]) { if (when[w] < 0) from[w - 1] = { lamp: c }; when[w] = 0; }
      for (let x = 0; x < n; x++) { const y = who[x], w = y > x ? of[x * n + y] : 0; if (w && who[(x & ~3) | (y & 3)] === ((y & ~3) | (x & 3))) { when[w] = 0; from[w - 1] = { cross: [x, y] }; } }
      const total = () => { let k = 0; for (let w = 1; w <= W; w++) if (when[w] >= 0) k++; return k; }; counts.push(total());
      for (let t = 0; ; t++) {
        const next = []; for (let x = 0; x < n; x++) { const y = who[x]; if (y < 0) continue; const own = when[of[x * n + y]]; if (own < 0 || own > t) continue; if (woke[x] < 0) woke[x] = t; for (let z = 0; z < n; z++) { const a = of[x * n + z], b = of[y * n + z]; if (b && when[b] < 0 && when[a] >= 0 && when[a] <= t && !from[b - 1]) { from[b - 1] = { was: a - 1, z, x, y }; next.push(b); } } }
        if (!next.length) break; for (const w of next) when[w] = t + 1; counts.push(total());
      }
      return { when: when.subarray(1), from, woke, counts };
    }

    /* the squares that can be the other half of a pair at x, so that every window stays lit */
    partners(who, x) { const L = []; if (who[x] !== EMPTY) return L; for (let y = 0; y < this.squares; y++) if (y !== x && who[y] === EMPTY) { who[x] = y; who[y] = x; if (this.all(who)) L.push(y); who[x] = who[y] = EMPTY; } return L; }
    /* and all the pairs that can still be placed */
    open(who) { const L = []; for (let x = 0; x < this.squares; x++) if (who[x] === EMPTY) for (let y = x + 1; y < this.squares; y++) if (who[y] === EMPTY) { who[x] = y; who[y] = x; if (this.all(who)) L.push([x, y]); who[x] = who[y] = EMPTY; } return L; }
    /* the rectangles that would have four dots with one more at x */
    closed(who, x) { const L = [], i = x >> 2, a = x & 3; for (let j = 0; j < this.rows; j++) if (j !== i) for (let b = 0; b < 4; b++) if (b !== a && who[4 * j + b] === DOT && who[4 * i + b] === DOT && who[4 * j + a] === DOT) L.push(this.of[x * this.squares + 4 * j + b] - 1); return L; }
  }

  const count = who => { let dots = 0, pairs = 0, lamps = 0; for (let c = 0; c < who.length; c++) if (who[c] === DOT) dots++; else if (who[c] === EMPTY) lamps++; else if (who[c] > c) pairs++; return { dots, pairs, lamps, pieces: dots + pairs }; };
  /* a board written row by row: * is a dot, o is empty, and every pair has a name of its own */
  const read = text => { const seen = {}, who = []; text.trim().split(/\s+/).forEach((t, c) => { if (t === '*') who[c] = DOT; else if (t === 'o') who[c] = EMPTY; else if (t in seen) { who[c] = seen[t]; who[seen[t]] = c; } else seen[t] = c; }); return who; };

  /* ---- twenty dots. Six rows hold two, one for each two columns, and every other row holds one ---- */
  const TWO = [[0, 1], [0, 2], [0, 3], [1, 2], [1, 3], [2, 3]];
  /* The dots are completed to twenty, and as few as possible are moved: row by row, and for every set s of twos that have their row already, the most dots that can
     stay. Where several ways are as good, chance decides */
  function twenty(who, chance = Math.random) {
    const rows = Array.from({ length: who.length / 4 }, (_, i) => [0, 1, 2, 3].filter(c => who[4 * i + c] === DOT)), way = []; let best = new Float64Array(64).fill(-1); best[0] = 0;
    for (const r of rows) { const next = new Float64Array(64).fill(-1), took = new Int8Array(64), luck = [...TWO, 0].map(() => chance() / 99), put = (s, k, v) => { if (v + luck[k] > next[s]) { next[s] = v + luck[k]; took[s] = k; } }; best.forEach((v, s) => { if (v < 0) return; put(s, 6, v + Math.min(1, r.length)); TWO.forEach((p, k) => { if (!(s >> k & 1)) put(s | 1 << k, k, v + p.filter(c => r.includes(c)).length); }); }); way.push(took); best = next; }
    for (let i = rows.length - 1, s = 63; i >= 0; i--) { const k = way[i][s]; if (k < 6) { rows[i] = TWO[k]; s ^= 1 << k; } else rows[i] = mixed(rows[i], chance).slice(0, 1); }
    const tally = [0, 0, 0, 0]; rows.forEach(r => { if (r.length === 1) tally[r[0]]++; }); for (const i of mixed(rows.map((_, i) => i).filter(i => !rows[i].length), chance)) { const c = mixed([0, 1, 2, 3], chance).sort((a, b) => tally[a] - tally[b])[0]; rows[i] = [c]; tally[c]++; }
    const out = who.map(v => v === DOT ? EMPTY : v); rows.forEach((r, i) => r.forEach(c => { const x = 4 * i + c; if (out[x] >= 0) out[out[x]] = EMPTY; out[x] = DOT; })); return out;
  }

  /* ---- how to go on. Pieces are taken off and put on again at random, and what is not worse is kept ---- */
  const grow = (H, who, chance) => { const E = [], L = []; for (let x = 0; x < who.length; x++) if (who[x] === EMPTY) E.push(x); E.forEach((x, i) => { for (let j = i + 1; j < E.length; j++) L.push([x, E[j]]); }); /* a pair that is refused once stays refused: with more pieces there is only less light */ for (const [x, y] of mixed(L, chance)) if (who[x] === EMPTY && who[y] === EMPTY) { who[x] = y; who[y] = x; if (!H.all(who)) who[x] = who[y] = EMPTY; } return who; };
  /* a search that can be stopped and goes on later: run(ms) says whether it is over. keep: the squares of pairs that must stay */
  class Search {
    constructor(H, who, keep = [], goal = 37, chance = Math.random) { this.H = H; this.start = [...who]; this.keep = new Set(keep); this.goal = goal; this.chance = chance; this.best = this.now = null; }
    run(ms) {
      const end = performance.now() + ms, { H, chance, keep } = this; do {
        if (!this.now || this.stuck > 2500) { this.now = grow(H, [...this.start], chance); this.size = count(this.now).pieces; this.stuck = 0; }
        else { const u = [...this.now], P = mixed(u.map((_, x) => x).filter(x => u[x] > x && !keep.has(x)), chance).slice(0, 2 + Math.floor(chance() * 5)); if (!P.length) { this.stuck = 1e9; if (this.best) return true; } for (const x of P) { u[u[x]] = EMPTY; u[x] = EMPTY; } grow(H, u, chance); const k = count(u).pieces; this.stuck = k > this.size ? 0 : this.stuck + 1; if (k >= this.size) { this.now = u; this.size = k; } }
        if (!this.best || this.size > this.most) { this.best = [...this.now]; this.most = this.size; if (this.most >= this.goal) return true; }
      } while (performance.now() < end); return false;
    }
  }
  /* A board with 37 pieces for each way to spread the eight single dots over the columns, up to the order of rows and columns: found by this search, and all of
     them are checked by the tests. The rows with two dots come first, in the order of TWO, then those with one, from the first column to the last */
  const BOARDS = {
    8000: '**AB *C*D *EF* G**H I*I* CJ** *KEo *LMF *NOM *PLA *OPJ *HDK *QBQ *oNG',
    7100: '**Ao *B*C *DE* F**G H*I* JJ** *KLK *CHM *LBA *MND *GOE *NPP *OoI Q*FQ',
    6200: '**AB *o*C *DE* F**G H*I* JJ** *KLM *BNo *CHA *NME *ODO *LKG P*QF Q*PI',
    6110: '**AB *C*D *EF* G**H o*G* II** *JoK *FBL *LJC *MNO *AMP *NDQ H*QK OP*E',
    5300: '**AB *C*D *EC* o**F A*o* GG** *HIJ *KLM *MNE *BJI *LKO F*ND P*HO Q*QP',
    5210: '**AB *C*A *DE* F**G H*H* Io** *JKE *IBL *LDM *GNJ *OCO M*Ko P*NP QF*Q',
    5111: '**AB *C*D *EF* G**G H*I* JK** *LMA *JDN *OoF *MLP *NQO I*EP BQ*K oHC*',
    4400: '**AB *C*D *AE* F**G H*o* IJ** *IKF *EDL *MBN *NJM K*oC L*GO P*QP O*HQ',
    4310: '**AB *B*C *DE* F**G o*H* IJ** *EKL *oMD *NOM *AGO H*IF P*QL J*KQ PC*N',
    4220: '**Ao *B*C *DE* F**G H*I* JJ** *KLK *AMN *NBE *OoM P*FQ I*GO QD*P HC*L',
    4211: '**AB *C*D *EF* G**H I*J* JD** *KBK *FoL *AEM *NOo P*IM L*GO QN*C HQP*',
    3320: '**AB *C*D *EF* G**H I*I* HJ** *ABK *LKM *JLN O*FO o*GC D*Mo EP*N QQ*P',
    3311: '**AB *o*C *DE* F**G H*I* JJ** *KLL *MDN *NGK B*OO P*PF A*QI HC*M QEo*',
    3221: '**AB *C*o *DE* F**G H*I* IJ** *KLo *MMN *EBO O*LA P*QC GP*F JD*N QKH*',
    2222: '**Ao *B*C *DE* F**G E*H* GI** *JCJ *IKA L*FK M*oL DN*O PO*P HNQ* QBM*'
  };
  function known(who) {
    const m = 14, tally = [0, 0, 0, 0], row = [], two = {}, one = [[], [], [], []]; for (let i = 0; i < m; i++) { row[i] = [0, 1, 2, 3].filter(c => who[4 * i + c] === DOT); if (row[i].length === 1) { tally[row[i][0]]++; one[row[i][0]].push(i); } else if (row[i].length === 2) two[row[i].join()] = i; else return null; }
    const order = [0, 1, 2, 3].sort((a, b) => tally[b] - tally[a]), name = order.map(c => tally[c]).join(''), text = BOARDS[name]; /* with twenty dots, and none in the way of another, the six rows with two are all different */ if (!text) return null; const B = read([...text.replace(/ /g, '')].join(' ')), at = TWO.map(p => two[p.map(k => order[k]).sort().join()]); order.forEach(c => at.push(...one[c])); const to = x => 4 * at[x >> 2] + order[x & 3], out = []; B.forEach((v, x) => { out[to(x)] = v < 0 ? v : to(v); }); return out;
  }

  /* two squares in one row or in one column: they are no corners of a rectangle */
  const online = (x, y) => (x >> 2) === (y >> 2) || (x & 3) === (y & 3);

  /* ---- squares that move. Every awake pair ties the heights of its two rows; what is left is a space of movements (paper, section 4) ---- */
  function ties(x, y, n) {
    const i = x >> 2, a = x & 3, j = y >> 2, b = y & 3, L = [], put = (...T) => { const v = new Float64Array(n); for (const [c, k] of T) v[c] += k; L.push(v); };
    if (a === b) { for (let c = 0; c < 4; c++) if (c !== a) put([4 * i + c, 1], [4 * j + c, -1]); }
    else { for (let c = 0; c < 4; c++) if (c !== a && c !== b) { put([4 * i + c, 1]); if (i !== j) put([4 * j + c, 1]); } put([4 * i + b, 1], [4 * j + a, -1]); } return L;
  }
  class Moves {
    /* The pairs wake up one by one, or two at a time where they cross, as in a board without lamps. stages: the pairs of each, and how many ways to move are
       left; when[w]: the stage at which a window lights up */
    constructor(H, who) {
      const n = this.n = H.squares, left = []; for (let x = 0; x < n; x++) if (who[x] > x) left.push(x); this.Q = []; this.stages = []; this.when = new Int16Array(H.windows).fill(-1); const up = new Int16Array(H.windows + 1), find = x => { while (up[x] !== x) x = up[x] = up[up[x]]; return x; }; for (let i = 0; i < up.length; i++) up[i] = i;
      const add = L => { for (const x of L) { const y = who[x]; left.splice(left.indexOf(x), 1); /* with z on the pair itself its own window is lit */ for (let z = 0; z < n; z++) { const r = find(H.of[x * n + z]), s = find(H.of[y * n + z]); if (r) up[r] = s; else up[s] = r; } for (const v of ties(x, y, n)) this.tie(v, this.stages.length); } for (let w = 1; w < up.length; w++) if (this.when[w - 1] < 0 && find(w) === 0) this.when[w - 1] = this.stages.length; this.stages.push({ pairs: L.map(x => [x, who[x]]), left: n - this.Q.length }); };
      while (left.length) { const x = left.find(x => find(H.of[x * n + who[x]]) === 0); if (x !== undefined) { add([x]); continue; } let two = null; for (const a of left) { const w = H.of[a * n + who[a]], b = left.find(b => b !== a && H.of[b * n + who[b]] === w); if (b !== undefined) { two = [a, b]; break; } } if (!two) break; add(two); }
      this.asleep = left.map(x => [x, who[x]]);
    }
    /* one more equation: what is new in it, square to all the others and of length one */
    tie(v, stage) { for (let k = 0; k < 2; k++) for (const { q } of this.Q) { let d = 0; for (let i = 0; i < this.n; i++) d += q[i] * v[i]; for (let i = 0; i < this.n; i++) v[i] -= d * q[i]; } const l = Math.hypot(...v); if (l > 1e-9) this.Q.push({ q: v.map(x => x / l), stage }); }
    /* the part of the heights g that the ties allow. on(stage) from 0 to 1: how tight they are */
    allow(g, on, out = new Float64Array(this.n)) { out.set(g); for (const { q, stage } of this.Q) { const k = on(stage); if (k <= 0) continue; let d = 0; for (let i = 0; i < this.n; i++) d += q[i] * g[i]; d *= k; for (let i = 0; i < this.n; i++) out[i] -= d * q[i]; } return out; }
  }

  /* the board of the paper, with 37 pieces and two lamps, and the one that Chen and Chen found for 16 rows, without any */
  const PAPER = read(`* * 1 2  * 3 * 4  * 5 5 *  6 * * 7  8 * 2 *  3 9 * *  7 10 8 *  13 * 14 15  16 10 * 16  o 6 * 9  1 * 13 o  4 * 15 14  17 17 * 18  18 19 * 19`);
  const SIXTEEN = read(`* * 1 1  * 2 * 3  * 4 5 *  6 * * 7  8 * 9 *  10 6 * *  11 12 * 13  13 7 * 11  14 15 16 *  16 17 14 *  15 18 10 *  19 19 17 *  12 3 8 *  20 21 21 *  18 5 20 *  2 9 4 *`);
  /* The same board with its rows and columns in another order, so the same number of windows is lit. Its free squares, which share no row and no column, go to the
     rows R and the columns C */
  function turned(who, R, C) {
    const L = who.flatMap((v, c) => v === EMPTY ? [c] : []), order = (n, from, to) => { const left = Array.from({ length: n }, (_, v) => v).filter(v => !to.includes(v)); return Array.from({ length: n }, (_, v) => from.includes(v) ? to[from.indexOf(v)] : left.shift()); }, r = order(who.length / 4, L.map(c => c >> 2), R), a = order(4, L.map(c => c & 3), C), go = c => 4 * r[c >> 2] + a[c & 3], w = Array(who.length);
    who.forEach((v, c) => { w[go(c)] = v >= 0 ? go(v) : v; }); return w;
  }

  const api = { EMPTY, DOT, KIND, TWO, BOARDS, House, Search, Moves, count, read, online, twenty, known, mixed, turned, PAPER, SIXTEEN };
  if (typeof module === 'object') module.exports = api; else root.Light = api;

  /* The same file is the worker that looks for a way to 37 while somebody plays. It is told the board; it answers with the most pieces it can reach from there
     with all the pairs that lie on it, and then with a board of 37 that keeps as many of them as it can, or says that it has none */
  if (typeof WorkerGlobalScope !== 'undefined' && root instanceof WorkerGlobalScope) {
    const H = new House(14); let job = 0; root.onmessage = ({ data }) => {
      const me = ++job, who = data.who, mine = who.map((_, x) => x).filter(x => who[x] > x), bare = () => who.map(v => v === DOT ? DOT : EMPTY); let S = new Search(H, who, mine), t = 0, drop = 0, reach = 0; const tell = (kind, b) => root.postMessage({ id: data.id, kind, who: b, pieces: count(b).pieces });
      (function go() {
        if (me !== job) return; const over = S.run(24); t += 24; if (!drop && S.most > reach) { reach = S.most; tell('reach', S.best); } if (S.most >= 37) { tell('way', S.best); return root.postMessage({ id: data.id, kind: 'end', pieces: reach }); }
        /* with all of them it does not get there: some have to go, first a few and then more */
        if (over || t > (drop ? 500 : 2600)) { t = 0; if (!drop) root.postMessage({ id: data.id, kind: 'end', pieces: reach }); if (++drop > 40) return root.postMessage({ id: data.id, kind: 'none' }); const stay = mixed([...mine], Math.random).slice(0, Math.max(0, mine.length - Math.ceil(drop / 2))), b = bare(); for (const x of stay) { b[x] = who[x]; b[who[x]] = x; } S = new Search(H, b, stay); } setTimeout(go, 0);
      })();
    };
  }
})(typeof self !== 'undefined' ? self : this);
