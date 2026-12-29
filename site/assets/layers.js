/* Layers: where every piece of a proof stands when it is seen whole, and the lane of every thread. Rows from the result to Mathlib; a thread that
   passes a row has a place of its own in it, so it goes past the pieces and never over one. Few crossings: Sugiyama, Tagawa and Toda (1981).
   Nothing here draws, so it is tested without a browser. */
(function (root) {
  'use strict';
  const PIECE = 1.2, LANE = .5, BAR_LANE = .25;

  /* pieces: the numbers of the pieces, top: the result, uses(i): what i hangs from.
     Gives back { row, rows, x, lanes }: the row of a piece (0: the result), how many there are, its place across, one between neighbours, and for each
     thread 'i,c', or 'i,' for one that is tied to the bar, the places across where it passes the rows between, and last where it is tied */
  function layers(pieces, top, uses) {
    const P = new Set(pieces), up = new Map(pieces.map(i => [i, uses(i).filter(c => P.has(c))])), down = new Map(pieces.map(i => [i, []]));
    for (const [i, L] of up) for (const c of L) down.get(c).push(i);

    /* 1. The rows: every piece stands above all that hangs from it, and as near as it can. One with more threads up than down goes up instead */
    const row = new Map(), left = new Map(pieces.map(i => [i, down.get(i).length])), order = [top]; row.set(top, 0);
    for (const i of order) for (const c of up.get(i)) { row.set(c, Math.max(row.get(c) || 0, row.get(i) + 1)); left.set(c, left.get(c) - 1); if (!left.get(c)) order.push(c); }
    const last = Math.max(...row.values());
    for (const i of [...order].reverse()) { const L = up.get(i); if (i !== top && L.length > down.get(i).length) row.set(i, Math.min(...L.map(c => row.get(c))) - 1); }

    /* 2. The lanes. A point is a piece or a place where a thread passes a row; the row after the last one is the bar */
    const id = [], of = new Map(), at = [], wide = [], above = [], below = [], point = (r, w, piece = null) => { const n = at.length; at.push(r); wide.push(w); id.push(piece); above.push([]); below.push([]); return n; };
    for (const i of order) of.set(i, point(row.get(i), PIECE, i));
    const chains = new Map(), plumb = new Set(), trunks = new Map(), tie = (a, b) => { above[a].push(b); below[b].push(a); };
    /* all the threads to one piece run together: a trunk hangs from it, and each one that needs it joins the trunk in the row above its own */
    const trunk = (c, r) => { const k = c + ',' + r; let v = trunks.get(k); if (v === undefined) { trunks.set(k, v = point(r, LANE)); tie(v, r + 1 < row.get(c) ? trunk(c, r + 1) : of.get(c)); } return v; };
    for (const i of order) {
      const a = of.get(i), r = row.get(i);
      for (const c of up.get(i)) { const L = []; for (let k = r + 1; k < row.get(c); k++) L.push(trunk(c, k)); tie(a, L.length ? L[0] : of.get(c)); chains.set(i + ',' + c, L); }
      if (!up.get(i).length) { const L = []; let b = a; for (let k = r + 1; k < last + 2; k++) { const v = point(k, BAR_LANE); tie(b, v); plumb.add(v); L.push(v); b = v; } chains.set(i + ',', L); }
    }

    /* 3. The order in each row. First as one meets them going up from the result, then by the middle of the neighbours, up and down in turn; the best is kept */
    const rows = Array.from({ length: last + 2 }, () => []), pos = new Float64Array(at.length), number = () => { for (const r of rows) for (let k = 0; k < r.length; k++) pos[r[k]] = k; };
    { const seen = new Uint8Array(at.length), todo = [of.get(top)]; while (todo.length) { const v = todo.pop(); if (seen[v]) continue; seen[v] = 1; rows[at[v]].push(v); for (let k = above[v].length - 1; k >= 0; k--) todo.push(above[v][k]); } }
    number();
    /* crossings between a row and the next: pairs in the wrong order, counted with a tree of sums */
    const between = r => {
      const n = rows[r + 1].length, T = new Int32Array(n + 1); let all = 0, c = 0;
      for (const v of rows[r]) { const E = above[v].map(u => pos[u]).sort((a, b) => a - b); for (const p of E) { let s = 0; for (let k = p + 1; k; k -= k & -k) s += T[k]; c += all - s; } for (const p of E) { for (let k = p + 1; k <= n; k += k & -k) T[k]++; all++; } }
      return c;
    };
    const crossings = () => { let c = 0; for (let r = 0; r + 1 < rows.length; r++) c += between(r); return c; };
    const pair = (a, b, N) => { let c = 0; for (const u of N[a]) for (const v of N[b]) if (pos[u] > pos[v]) c++; return c; };
    let best = crossings(), kept = rows.map(r => r.slice()); const key = new Float64Array(at.length);
    for (let turn = 0, idle = 0; turn < 40 && idle < 6 && best; turn++) {
      const rising = turn % 2 === 0, N = rising ? below : above;
      for (let k = 1; k < rows.length; k++) {
        const r = rows[rising ? k : rows.length - 1 - k];
        for (const v of r) { const L = N[v]; let s = 0; for (const u of L) s += pos[u]; key[v] = L.length ? s / L.length : pos[v]; }
        r.sort((a, b) => key[a] - key[b] || (turn & 2 ? pos[b] - pos[a] : pos[a] - pos[b])); for (let j = 0; j < r.length; j++) pos[r[j]] = j;
        for (let j = 0; j + 1 < r.length; j++) { const a = r[j], b = r[j + 1]; if (pair(a, b, below) + pair(a, b, above) > pair(b, a, below) + pair(b, a, above)) { r[j] = b; r[j + 1] = a; pos[b] = j; pos[a] = j + 1; } }
      }
      const c = crossings(); if (c < best) { best = c; kept = rows.map(r => r.slice()); idle = 0; } else idle++;
    }
    kept.forEach((r, k) => { rows[k] = r; }); number();

    /* 4. The places. A trunk and the piece that it hangs from, or a thread to the bar and its piece, are one stiff rod, broken only where it has to let another one through; everything else is drawn towards what it is tied to,
       and a little to the middle, as far as its neighbours leave room */
    const lane = v => id[v] === null, rod = Int32Array.from(at, (_, v) => v);
    /* where two rods would cross, the thread to the bar stays whole first, then the trunk, and last a piece over its trunk */
    for (const r of rows) {
      const held = new Float64Array(r.length).fill(-1);
      for (const kind of [v => plumb.has(v) ? below[v][0] : undefined, v => lane(v) && !plumb.has(v) ? below[v].find(lane) : undefined, v => lane(v) ? undefined : below[v].find(lane)]) {
        const room = new Float64Array(r.length + 1).fill(Infinity); for (let k = r.length - 1; k >= 0; k--) room[k] = held[k] < 0 ? room[k + 1] : Math.min(room[k + 1], held[k]);
        let was = -1; r.forEach((v, k) => { const u = held[k] < 0 ? kind(v) : undefined; if (u !== undefined && pos[u] > was && pos[u] < room[k]) { held[k] = pos[u]; rod[v] = rod[u]; } was = Math.max(was, held[k]); });
      }
    }
    const before = at.map(() => new Map()), after = at.map(() => new Map()), pull = at.map(() => []), heads = at.map((_, v) => v).filter(v => rod[v] === v);
    for (const r of rows) for (let k = 1; k < r.length; k++) { const a = rod[r[k - 1]], b = rod[r[k]], d = (wide[r[k - 1]] + wide[r[k]]) / 2; if (d > (before[b].get(a) || 0)) { before[b].set(a, d); after[a].set(b, d); } }
    at.forEach((_, v) => { for (const u of above[v]) { const a = rod[v], b = rod[u]; if (a === b) continue; const w = lane(v) && lane(u) || plumb.has(u) ? 8 : above[v].length === 1 && below[u].length === 1 ? 3 : 1; pull[a].push([b, w]); pull[b].push([a, w]); } });
    /* as far to the left as it goes and as far to the right: the middle of both is a place for everything, and the relaxation starts there */
    const x = new Float64Array(at.length), far = new Float64Array(at.length), line = [], wait = Int32Array.from(before, m => m.size); for (const v of heads) if (!wait[v]) line.push(v);
    for (const a of line) for (const [b, d] of after[a]) { x[b] = Math.max(x[b], x[a] + d); if (!--wait[b]) line.push(b); }
    const most = line.reduce((m, v) => Math.max(m, x[v]), 0); for (let k = line.length - 1; k >= 0; k--) { const a = line[k]; far[a] = most; for (const [b, d] of after[a]) far[a] = Math.min(far[a], far[b] - d); } for (const v of line) x[v] = (x[v] + far[v]) / 2 - most / 2;
    for (let turn = 0; turn < 240; turn++) for (let k = 0; k < line.length; k++) {
      const b = line[turn % 2 ? line.length - 1 - k : k]; let s = 0, n = .06; for (const [u, w] of pull[b]) { s += x[u] * w; n += w; }
      let lo = -Infinity, hi = Infinity; for (const [u, d] of before[b]) lo = Math.max(lo, x[u] + d); for (const [u, d] of after[b]) hi = Math.min(hi, x[u] - d); x[b] = Math.max(lo, Math.min(hi, s / n));
    }
    for (let v = 0; v < at.length; v++) x[v] = x[rod[v]];
    return { row, rows: last + 1, crossings: best, x: new Map(order.map(i => [i, x[of.get(i)]])), lanes: new Map([...chains].map(([k, L]) => [k, L.map(v => x[v])])) };
  }

  /* A thread through its places P = [[x, y], ...]: it leaves a piece towards where it goes, and runs straight along a lane. go(x1, y1, c1x, c1y, c2x, c2y, x2, y2) gets every part;
     what goes on in one straight line is one part */
  function through(P, go, tied = false) {
    const n = P.length - 1;
    for (let k = 0; k < n;) {
      let j = k + 1; if (Math.abs(P[j][0] - P[k][0]) < .01) while (j < n && Math.abs(P[j + 1][0] - P[k][0]) < .01) j++;
      const [x, y] = P[k], [X, Y] = P[j], dx = X - x, dy = Y - y; go(x, y, x + (k ? 0 : dx * .28), y + dy * (k ? .5 : .42), X - (j < n || tied ? 0 : dx * .28), Y - dy * (j < n || tied ? .5 : .42), X, Y); k = j;
    }
  }
  /* Places in a row, from left to right, moved as little as can be (in squares) until neighbours are d apart, or as far as the room from lo to hi lets them. Places that
     push each other go together around their middle */
  function spread(X, d, lo, hi) {
    const n = X.length, B = []; d = n > 1 ? Math.min(d, (hi - lo) / (n - 1)) : 0;
    X.forEach((x, k) => { let sum = x - k * d, many = 1; while (B.length && B.at(-1)[0] / B.at(-1)[1] > sum / many) { const [s, m] = B.pop(); sum += s; many += m; } B.push([sum, many]); });
    return B.flatMap(([s, m]) => Array(m).fill(Math.max(lo, Math.min(hi - (n - 1) * d, s / m)))).map((x, k) => x + k * d);
  }
  root.Layers = { layers, through, spread };
  if (typeof module !== 'undefined') module.exports = root.Layers;
})(typeof window !== 'undefined' ? window : globalThis);
