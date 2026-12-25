/* The S3 rule and the 3n-8 construction. Pure functions: used by the page and by site/tests. */
(function (root) {
  'use strict';
  const key = t => t.join('-');

  /* Two triangles clash when they share exactly one corner and the sides facing it cross.
     Returns the shared corner and both sides, or null. */
  function clash(s, t) {
    const shared = s.filter(v => t.includes(v));
    if (shared.length !== 1) return null;
    const r = shared[0];
    const p = s.filter(v => v !== r).sort((x, y) => x - y);
    const q = t.filter(v => v !== r).sort((x, y) => x - y);
    const inside = v => p[0] < v && v < p[1];
    return inside(q[0]) !== inside(q[1]) ? { r, p, q } : null;
  }

  function triples(n) {
    const out = [];
    for (let a = 0; a < n; a++) for (let b = a + 1; b < n; b++) for (let c = b + 1; c < n; c++) out.push([a, b, c]);
    return out;
  }

  /* The three disjoint parts A, B, C of the construction in the paper. */
  function fan(n) {
    const out = [];
    for (let j = 2; j < n; j++) out.push({ id: 'A' + j, part: 0, t: [0, 1, j] });
    for (let i = 2; i < n - 1; i++) out.push({ id: 'B' + i, part: 1, t: [0, i, i + 1] });
    for (let i = 1; i < n - 2; i++) out.push({ id: 'C' + i, part: 2, t: [i, i + 1, i + 2] });
    return out;
  }

  function blocker(t, family) {
    for (const s of family) { const c = clash(t, s); if (c) return { s, ...c }; }
    return null;
  }

  function fits(n, family) {
    const have = new Set(family.map(key));
    return triples(n).filter(t => !have.has(key(t)) && !blocker(t, family));
  }

  function rng(seed) {
    return () => {
      seed = (seed + 0x6D2B79F5) | 0;
      let x = Math.imul(seed ^ (seed >>> 15), 1 | seed);
      x = (x + Math.imul(x ^ (x >>> 7), 61 | x)) ^ x;
      return ((x ^ (x >>> 14)) >>> 0) / 4294967296;
    };
  }

  /* Add triangles in random order, skipping every clash. The result is always full. */
  function randomFull(n, seed) {
    const all = triples(n), rand = rng(seed), out = [];
    for (let i = all.length - 1; i > 0; i--) { const j = Math.floor(rand() * (i + 1)); [all[i], all[j]] = [all[j], all[i]]; }
    for (const t of all) if (!blocker(t, out)) out.push(t);
    return out;
  }

  const api = { key, clash, triples, fan, blocker, fits, rng, randomFull };
  if (typeof module !== 'undefined') module.exports = api; else root.S3 = api;
})(this);
