# Independent audit: explicit Eberhart nonagon

25 December 2026. **Mathematical and local formal audit PASS.** This is an independent automated mathematical review, not a human referee report. Final manuscript visual audit recorded separately after the exact PDF is frozen.

## Exact scope and source

- Carl Eberhart, *Revisiting the quadrisection problem of Jacob Bernoulli*, Forum Geometricorum 18 (2018), pp. 7–16; [arXiv:1611.06658v1](https://arxiv.org/abs/1611.06658), posted 21 November 2016, §6, Conjecture 1, PDF p. 7. The conjecture has two assertions: a global upper bound of `2n+1` quadrisections on a convex `(2n+1)`-gon and exact attainment of this count when sufficiently close to regular. We refute the global bound, not the near-regular assertion.
- Eberhart, *A model for the space of convex quadrilaterals*, [arXiv:2609.26961v1](https://arxiv.org/abs/2609.26961), submitted 22 September 2026, [§5 Questions, full text](https://arxiv.org/html/2609.26961v1), PDF p. 10 / HTML line 192. It restates the global upper bound, explicitly records unsuccessful earlier attempts, and distinguishes possible quadrisections (two perpendicular bisectors) from genuine four-equal-area quadrisections. The result here proves the latter, not merely two area bisectors. The separate question in that same paragraph about the maximum finite number for quadrilaterals is not addressed.
- The 2016 abstract speaks of perpendicular segments; the 2026 text of perpendicular lines. For the exhibited family, all crossings occur at the origin strictly inside the polygon (a whole unit ball is contained). Restricting either line to the polygon leaves a nondegenerate segment determining its supporting line; our distinct unordered line pairs thus remain distinct as pairs of segments.
- **Prior refutation of the $2n+1$ bound**: John Seamons, [*Two Exact Witnesses for Perpendicular Quadrisection*](https://doi.org/10.5281/zenodo.23462455), Zenodo (version 1, 20 October 2026; concept DOI `10.5281/zenodo.23462454`), holds chronological priority for first refuting the $2n+1$ upper-bound clause via a strictly convex integer pentagon $(0,-20), (14,0), (12,9), (-12,9), (-14,0)$ (area $514$) with at least $7$ perpendicular quadrisections. The present integer nonagon is an independent, elementary, Lean 4-formalized strengthening refuting finiteness itself (exhibiting a continuum / open real interval of quadrisections for a convex odd-gon).
- Both official arXiv version histories still showed only v1 when rechecked. The earlier theorem for triangles and the recent work on simplex quadrisections do not concern the present nine-vertex construction. Do not assert absolute priority beyond the literature searches, or claim central symmetry alone makes all orientations quadrisections; the construction depends on actual quarter-turn symmetry of the original octagon.

## Mathematical check

The square has area 576. Removing the three other right triangles gives common region D of area 522. Completing the fourth equal cut creates the quarter-turn-invariant octagon O of area 504. Replacing the northeast cut triangle of area 18 by the quadrilateral with vertices `(12,3),(12,12),(3,12),(10,10)`, also of area 18, leaves area 504. All nine nonagon vertices are genuine, exposed by sums of the two incident outward normals, and the half-plane region equals the convex hull of those vertices by vertical sections. The origin is interior.

For `|t|<1/4`, both removed regions are contained in `[3,12]^2`, so `u=x+t y` and `v=y−t x` are strictly positive there, bounded below by `3−12|t|>0`. Thus only the same `u,v>0` quadrant is affected by either cut, by equal area. The quarter-turn changes `(u,v)` to `(-v,u)`, preserves actual product Lebesgue area and O, hence preserves area 126 for all four sectors. The separating lines are null: the line `v=0` is a graph with one-point vertical fibers and the other is its rotation. The four sectors cover the body, overlaps null. The direction vectors `(−t,1),(1,t)` are nonzero and perpendicular. If two unoriented unordered pairs at `s,t` agree, the point `(1,t)` belongs to one of the corresponding two lines at `s`; either `s=t` or `st=−1`, the latter impossible since `|st|<1/16`. Therefore there is an injective open-real-interval family of quadrisections, not merely nine or a large finite numerical count.

## Exact Lean theorem and local check

Source hashes at final cold rebuild (matching `SHA256SUMS`):

| File | SHA-256 |
|---|---|
| `lean/CornerCuts.lean` | `d0ea91577ff3ab4d2f473651c74848e1888a34d39df87441af79f4e205fde32c` |
| `lean/Nonagon.lean` | `8a528f47638fb6a5f9e92c5127c682887d9dd272edc3966050e376f4667f0bf9` |
| `lean/Crosses.lean` | `29e5fbeffa2766e6301610217d792f79ac1144be3f494847d44e11d535e613ed` |
| `lean/Area.lean` | `0e8218b0494c4dd44ebff6b7fbd6b26131c3184d39294f468f22f7bd44a899d3` |
| `lean/main.lean` | `9bdae1038d7925691e2edf4d157d251542442ff153b34a0a029359de3832d440` |
| `scripts/check.py` | `4f1f9bd9491489656019afdf0d665bdc1c486516c353320bd713b13d304815dd` |
| `scripts/audit.lean` | `99d7fb2695d6c40d15229996932892af7f8917bc7e9312724c52255565cfcb8d` |

All five source modules were copied into a fresh temporary directory without existing `.olean` objects via `scripts/check.py` and independently compiled in dependency order under the pinned repository toolchain with `-DwarningAsError=true` and default elaborator limits (no `set_option maxHeartbeats` increases). The final theorem `Eberhart.eberhart_counterexample` literally gives a finite set V of card 9, a set K equal to its convex hull, compact and convex and with nonempty interior, K's actual Mathlib extreme points exactly V, and infinitely many unordered pairs C of genuine perpendicular lines with crossing interior and each actual Lebesgue area `volume K / 4`. No auxiliary premises. `Eberhart.continuum_quadrisections` gives the injective real-interval parameter family and `Eberhart.each_area_126` exact areas. Source-level scope matches the original question.

`scripts/audit.lean` independently traversed the entire environment, selecting every owned declaration of all five committed modules, rather than auditing only the top theorem. All 164 owned declarations depended only on the standard axioms `propext`, `Classical.choice`, `Quot.sound`, and `.github/check_axioms.py` confirmed all 6 headline theorems from `.github/axioms.lean`. This is a local clean rebuild; exact-head GitHub Actions CI remains a separate release gate.

## Independent rational verifier

`verify_nonagon.py` uses only Python's standard-library `Fraction`, a separately implemented half-plane polygon clipping algorithm, shoelace areas, edge determinants, supporting linear forms, and normalized unoriented line signatures. It reproduces exactly the nine vertices and all nine supporting maxima, strict positive turns, area tuple `(576,522,504,504,18,18)`, quarter-turn symmetry of O, and the universal cut margin via the cut-closure vertices' membership in `[3,12]^2`. It checks 553 distinct rational cross parameters through the open interval, including ±0.249999, each with four areas exactly 126.

Deliberate negative controls are detected:

- Alter both right-hand sides 90 to 91: quadrants at zero become `(2303/18,126,126,126)`.
- Move vertex `(10,10)` to `(10,9)`: area becomes `999/2` and hull differs.
- Test outside the guaranteed interval at `t=1/2`: quadrants `(1017/8,126,126,999/8)`.

Exact verifier SHA-256 `d6c516d3b305c8bcf00fabfc0975cdbe2867a4a691de1c353c3dfae7907f0c26`; output `342fb67f33770215037eec20b95a846ccb2ef96ba85ff83d2d11d5de8c098a77`. Finite tests are not substituted for the proof for all real t. They provide supplementary independent checks of numerical constants and indexing.

## Final manuscript visual audit

The final frozen two-page source `paper.tex` (`ece6b3d56f53bbaa9472010b3b0d641f5bec4e07f1caeb621bb176cc63b7704f`) and PDF `paper.pdf` (`b41a302dfa15e5fb16e57fe0dfbc12b9abb498a1b4c1e5d3d4aecabd5d5f733c`) were compiled with `tectonic --reruns 2 paper.tex` (zero warnings or errors) and rendered at high resolution. Both pages were individually visually inspected: legible mathematics, exact figure coordinates and well-spaced labels (`(10,10)` and `18`), scope and all three citations (Eberhart 2016/2018, Eberhart 2026, Seamons 2026) present, no overlap or clipping, compact two-page layout. Visual and mathematical audit PASS. Any subsequent change requires recompiling and reviewing the exact final PDF again.
