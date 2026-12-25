# Independent audit: explicit Eberhart nonagon

25 December 2026. **Mathematical and local formal audit PASS.** This is an independent automated mathematical review, not a human referee report. Final manuscript visual audit recorded separately after the exact PDF is frozen.

## Exact scope and source

- Carl Eberhart, *Revisiting the quadrisection problem of Jacob Bernoulli*, Forum Geometricorum 18 (2018), pp. 7–16; [arXiv:1611.06658v1](https://arxiv.org/abs/1611.06658), posted 21 November 2016, §6, Conjecture 1, PDF p. 7. The conjecture has two assertions: a global upper bound of `2n+1` quadrisections on a convex `(2n+1)`-gon and exact attainment of this count when sufficiently close to regular. We refute the global bound, not the near-regular assertion.
- Eberhart, *A model for the space of convex quadrilaterals*, [arXiv:2609.26961v1](https://arxiv.org/abs/2609.26961), submitted 22 September 2026, [§5 Questions, full text](https://arxiv.org/html/2609.26961v1), PDF p. 10 / HTML line 192. It restates the global upper bound, explicitly records unsuccessful earlier attempts, and distinguishes possible quadrisections (two perpendicular bisectors) from genuine four-equal-area quadrisections. The result here proves the latter, not merely two area bisectors. The separate question in that same paragraph about the maximum finite number for quadrilaterals is not addressed.
- The 2016 abstract speaks of perpendicular segments; the 2026 text of perpendicular lines. For the exhibited family, all crossings occur at the origin strictly inside the polygon (a whole unit ball is contained). Restricting either line to the polygon leaves a nondegenerate segment determining its supporting line; our distinct unordered line pairs thus remain distinct as pairs of segments.
- Both official arXiv version histories still showed only v1 when rechecked. The earlier theorem for triangles and the recent work on simplex quadrisections do not concern the present nine-vertex construction. Do not assert absolute priority beyond the literature searches, or claim central symmetry alone makes all orientations quadrisections; the construction depends on actual quarter-turn symmetry of the original octagon.

## Mathematical check

The square has area 576. Removing the three other right triangles gives common region D of area 522. Completing the fourth equal cut creates the quarter-turn-invariant octagon O of area 504. Replacing the northeast cut triangle of area 18 by the quadrilateral with vertices `(12,3),(12,12),(3,12),(10,10)`, also of area 18, leaves area 504. All nine nonagon vertices are genuine, exposed by sums of the two incident outward normals, and the half-plane region equals the convex hull of those vertices by vertical sections. The origin is interior.

For `|t|<1/4`, both removed regions are contained in `[3,12]^2`, so `u=x+t y` and `v=y−t x` are strictly positive there, bounded below by `3−12|t|>0`. Thus only the same `u,v>0` quadrant is affected by either cut, by equal area. The quarter-turn changes `(u,v)` to `(-v,u)`, preserves actual product Lebesgue area and O, hence preserves area 126 for all four sectors. The separating lines are null: the line `v=0` is a graph with one-point vertical fibers and the other is its rotation. The four sectors cover the body, overlaps null. The direction vectors `(−t,1),(1,t)` are nonzero and perpendicular. If two unoriented unordered pairs at `s,t` agree, the point `(1,t)` belongs to one of the corresponding two lines at `s`; either `s=t` or `st=−1`, the latter impossible since `|st|<1/16`. Therefore there is an injective open-real-interval family of quadrisections, not merely nine or a large finite numerical count.

## Exact Lean theorem and local check

Source hashes at independent cold rebuild:

| Module | SHA-256 |
|---|---|
| `CornerCuts.lean` | `63e125ee01a999d4d1947cbcb45e067e0e0d285e934a6df50702f9314e6e08ef` |
| `Crosses.lean` | `652ce9625602692436ed7e2d78a1df1b8c251e473ae37081dbc4f7d01c8c56f4` |
| `Area.lean` | `ff03ee5aaad133949c7c3694e8a7a78e0c3345b3d14524b70cc4901540fecf0f` |
| `Nonagon.lean` | `c5907e6fa2a32416288ed017601720a577a414eab6fda0a53ed7fb14381d665a` |
| `Counterexample.lean` | `05429ce6db6ddd596453e2147b7150e1a1b1ec513df4432bdf47c3e7b0d6dfff` |

All five source modules were copied into a fresh private directory without their draft `.olean` objects and independently compiled in dependency order under the pinned repository toolchain with warnings-as-errors. The final theorem `Eberhart.eberhart_counterexample` literally gives a finite set V of card 9, a set K equal to its convex hull, compact and convex and with nonempty interior, K's actual Mathlib extreme points exactly V, and infinitely many unordered pairs C of genuine perpendicular lines with crossing interior and each actual Lebesgue area `volume K / 4`. No auxiliary premises. `Eberhart.continuum_quadrisections` gives the injective real-interval parameter family and `Eberhart.each_area_126` exact areas. Source-level scope matches the original question.

`AuditAllOwned` independently traversed the entire environment, selecting every owned declaration of all five listed modules, rather than auditing only the top theorem. All 164 declarations depended only on the standard axioms `propext`, `Classical.choice`, `Quot.sound`. Exact cold-build log hash `92fd63b0273b908531993f13e16c5e72b49a4df2b3592688d1605d9fdd1aac8f`, all-owner audit source hash `f543b25888dfffe7dc036e7800a157803a68df33718f103afa4ecc0f96152aa6`, audit log hash `7a15a8ea6174c4f7f191cea93850973845398ca9b5be0625fd98a3f26652a0c6`. This is a local clean rebuild, not a claim about a publication commit or remote CI.

## Independent rational verifier

`verify_nonagon.py` uses only Python's standard-library `Fraction`, a separately implemented half-plane polygon clipping algorithm, shoelace areas, edge determinants, supporting linear forms, and normalized unoriented line signatures. It reproduces exactly the nine vertices and all nine supporting maxima, strict positive turns, area tuple `(576,522,504,504,18,18)`, quarter-turn symmetry of O, and the universal cut margin via the cut-closure vertices' membership in `[3,12]^2`. It checks 553 distinct rational cross parameters through the open interval, including ±0.249999, each with four areas exactly 126.

Deliberate negative controls are detected:

- Alter both right-hand sides 90 to 91: quadrants at zero become `(2303/18,126,126,126)`.
- Move vertex `(10,10)` to `(10,9)`: area becomes `999/2` and hull differs.
- Test outside the guaranteed interval at `t=1/2`: quadrants `(1017/8,126,126,999/8)`.

Exact verifier SHA-256 `d6c516d3b305c8bcf00fabfc0975cdbe2867a4a691de1c353c3dfae7907f0c26`; output `342fb67f33770215037eec20b95a846ccb2ef96ba85ff83d2d11d5de8c098a77`. Finite tests are not substituted for the proof for all real t. They provide supplementary independent checks of numerical constants and indexing.

## Final manuscript visual audit

The final frozen two-page source `de248f239830bd6f51c6b570f6656faed22c20db2662fbb56853bb22da61b31d` and PDF `cbaa6421238b2b32048b82dc7dd395706f9d5b8c5715e1009e54f28a6a4431b6` were copied/hashed and rendered independently at 150 dpi. Both pages were individually visually inspected: legible mathematics, exact figure coordinates and labels, scope and both source citations present, no overlap or clipping, compact two-page layout. Mathematical review PASS. The earlier recommendation on wording of the 164-declaration audit was incorporated exactly, and both updated pages were rechecked. Any subsequent change requires recompiling and reviewing the exact final PDF again.
