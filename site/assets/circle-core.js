/* Two-coloured circles and the shapes nobody can escape. Pure functions, used by the page and by site/tests. */
(function (root) {
  'use strict';
  /* The seven copies of the 1:2:4 triangle in a regular heptagon (the lines of the Fano plane). */
  const LINES = [0, 1, 2, 3, 4, 5, 6].map(i => [i, (i + 1) % 7, (i + 3) % 7]);
  const SPECIAL = [{ g: [1, 2, 4], n: 7 }, { g: [1, 2, 5], n: 8 }, { g: [1, 2, 9], n: 12 }, { g: [2, 3, 7], n: 12 }];

  /* index of a one-coloured line, given the colours of the seven points */
  const trap = col => LINES.findIndex(l => col(l[0]) === col(l[1]) && col(l[1]) === col(l[2]));

  /* Shapes are integer arcs a+b+c=M. Find the least t such that winding the circle t times sends the
     triangle to one with the centre strictly inside: all of ta, tb, tc mod M below M/2, or all above. */
  const M = 83160;                                   /* divisible by 7, 8 and 12 */
  function winding(a, b, c, m = M) {
    for (let t = 1; 2 * t <= m; t++) {
      const x = 2 * (t * a % m), y = 2 * (t * b % m), z = 2 * (t * c % m);
      if ((x > 0 && y > 0 && z > 0 && x < m && y < m && z < m) || (x > m && y > m && z > m)) return t;
    }
    return 0;
  }
  /* same test for real arcs, used only to colour the map */
  function windingReal(a, b, cap) {
    const c = 1 - a - b;
    for (let t = 1; t <= cap; t++) {
      const x = t * a % 1, y = t * b % 1, z = t * c % 1;
      if (x < .5 ? (y < .5 && z < .5) : (y > .5 && z > .5)) return t;
    }
    return 0;
  }
  /* the nearest shape whose three arcs are at least e: where the mark stays when the pointer goes on past the edge of the map */
  function within(a, b, e) {
    let L = [a, b, 1 - a - b].map(v => v - e), on = [true, true, true];
    for (let i = 0; i < 3; i++) { const n = on.filter(Boolean).length, d = (L.reduce((s, v, k) => on[k] ? s + v : s, 0) - 1 + 3 * e) / n; L = L.map((v, k) => on[k] ? v - d : 0); on = L.map((v, k) => on[k] && v > 0); }
    return [L[0] + e, L[1] + e];
  }
  /* colour of position p (integer mod m) in the painting with 2t equal arcs */
  const stripe = (t, p, m = M) => 2 * (t * (((p % m) + m) % m) % m) < m ? 0 : 1;

  /* a colouring of the regular n-gon without an exact one-coloured copy, reflections included */
  function dodge(n, [a, b]) {
    const masks = new Set();
    for (let i = 0; i < n; i++) for (const s of [a, b]) masks.add(1 << i | 1 << (i + s) % n | 1 << (i + a + b) % n);
    for (let c = 0; c < 1 << n; c++) if ([...masks].every(m => (c & m) && (c & m) !== m)) return Array.from({ length: n }, (_, i) => c >> i & 1);
    return null;
  }
  const api = { LINES, SPECIAL, M, trap, winding, windingReal, within, stripe, dodge };
  if (typeof module !== 'undefined') module.exports = api; else root.Circle = api;
})(this);
