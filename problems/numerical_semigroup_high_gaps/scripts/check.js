"use strict";
// Independent exhaustive census of high-gap numerical semigroups F <= 19.
// Bit i-1 denotes membership of i below or equal to F. Zero and all integers
// above F belong to every semigroup in this enumeration.
// Run: node check.js
let irrs = [];
let tested = 0, beyond = 0, sets = 0;
function specialMask(S, F) {
  let G = 0;
  let has = x => x === 0 || x > F || Boolean(S & (1 << (x - 1)));
  for (let g = 1; g <= F; g++) {
    if (!has(g) && has(2 * g)) {
      let good = true;
      for (let t = 1; t + g <= F; t++) {
        if (has(t) && !has(g + t)) {
          good = false;
          break;
        }
      }
      if (good) G |= 1 << (g - 1);
    }
  }
  return G;
}
const pop = x => {
  let n = 0;
  while (x) { n++; x &= x - 1; }
  return n;
};
const all = [], bad = [];
for (let F = 1; F <= 19; F++) {
  let row = [], universe = (1 << F) - 1;
  for (let S = 0; S < (1 << (F - 1)); S++) {
    let has = x => x === 0 || x > F || Boolean(S & (1 << (x - 1)));
    let good = true;
    for (let a = 1; a < F && good; a++) {
      if (has(a)) {
        for (let b = 1; a + b <= F; b++) {
          if (has(b) && !has(a + b)) {
            good = false;
            break;
          }
        }
      }
    }
    if (!good) continue;
    let G = specialMask(S, F);
    row.push([S, G]);
    // An irreducible proper numerical semigroup has exactly one special gap.
    if (pop(G) === 1) irrs.push({ S, F });
  }
  for (let [S, G] of row) {
    // All special gaps must exceed F/2.
    if (G & ((1 << (F >> 1)) - 1)) continue;
    tested++;
    if (pop(G) > 6) beyond++;
    // Extend the membership bitmask of each candidate through the target F
    // and retain irreducible oversemigroups of S. Collapse identical masks of
    // excluded special gaps, since equal masks cannot coexist irredundantly.
    let masks = [...new Set(irrs
      .map(({ S: T, F: f }) => T | (universe ^ ((1 << f) - 1)))
      .filter(T => (T & S) === S)
      .map(T => G & ~T)
      .filter(Boolean))];
    sets += masks.length;
    let lengths = new Set(), visited = new Set();
    function visit(chosen, covered) {
      let key = chosen.slice().sort((a, b) => a - b).join(",");
      if (visited.has(key)) return;
      visited.add(key);
      if (covered === G) {
        lengths.add(chosen.length);
        return;
      }
      // Every completion must cover this uncovered special gap.
      let gap = (G & ~covered) & -(G & ~covered);
      for (let A of masks) {
        if (!(A & gap)) continue;
        let next = [...chosen, A];
        // Prune immediately if a component has lost its private gap.
        if (next.some((B, i) => !(B & ~next.reduce(
          (U, C, j) => i === j ? U : U | C, 0)))) continue;
        visit(next, covered | A);
      }
    }
    visit([], 0);
    let ls = [...lengths].sort((a, b) => a - b);
    if (ls.at(-1) !== pop(G) || ls.length !== ls.at(-1) - ls[0] + 1)
      bad.push({ F, S, G, ls });
  }
  all.push({ F, semigroups: row.length });
}
console.log(JSON.stringify({ tested, beyond, sets, bad, all }, null, 2));
if (bad.length) process.exitCode = 1;
