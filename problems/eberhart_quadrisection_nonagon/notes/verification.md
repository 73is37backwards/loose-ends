# Verification

The source theorem uses actual compact convex subsets of the real plane and unordered pairs of unoriented perpendicular affine lines through an interior point. Boundary lines have zero two-dimensional Lebesgue measure. Precisely nine genuine extreme (indeed exposed) vertices are proved; this is not a polygon with artificial collinear vertices.

## Formal development

Pinned repository Lean 4.36.0 and exact Mathlib revision. All five modules built in repository layout; all five were independently rebuilt cold from exact source with warnings as errors, without existing project proof artifacts. The full audit covered all 164 owned declarations: only the three standard axioms propext, Classical.choice and Quot.sound. Exact-head GitHub Actions CI remains a separate release gate.

- CornerCuts: actual measurable square and clipped polygon sets, rational Fubini cut areas, confinement of two equal-area cuts, compactness.
- Nonagon: nine integral vertices, exact finite convex hull, exposed point identities, exact extreme set, nonempty interior.
- Crosses: quarter-turn preservation of Lebesgue area; old and new cuts entirely in the same open rotated quadrant; all four areas equal; perpendicular line parametrization, zero-measure lines, injectivity of unordered line pairs on the open slope interval.
- Area: union and boundary-null identities, exact nonagon area 504 and every quadrant area 126.
- main: actual `IsQuadrisection` relation and literal counterexample with infinitely many genuine quadrisections. The continuous parameter family is injective.

Headlines: Eberhart.nonagon_eq_hull, Eberhart.extreme_points_nonagon, Eberhart.nonagon_area, Eberhart.each_area_126, Eberhart.continuum_quadrisections, Eberhart.eberhart_counterexample. These have no external mathematical premises.

Reproduce from repository root:

```sh
lake build problems.eberhart_quadrisection_nonagon.lean.main
lake env python3 problems/eberhart_quadrisection_nonagon/scripts/check.py
lake env lean -DwarningAsError=true problems/eberhart_quadrisection_nonagon/scripts/audit.lean
python3 problems/eberhart_quadrisection_nonagon/scripts/verify_nonagon.py
```

## Supplemental independent exact tests

The rational checker reconstructs the nine distinct strict-turn vertices by polygon clipping, checks exposed normals, exact areas of the square (576), common region (522), octagon/nonagon (504), and both removed regions (18 each), exact area 126 in each quadrant for 553 distinct rational slope crosses, and the universal positive margin from the cut confinement. Negative controls: changing both corner thresholds to 91, changing the intermediate vertex, and taking a slope outside the claimed interval. All tests passed; the tests are supplemental and not a substitute for the Lean proof. See [independent audit](independent-audit.md) for the exact results.

The original 2016 source and September 2026 restatement were independently read; the distinction between the global upper bound and the near-regular clause is explicit. Priority checks and their limitations are documented in [priority.md](priority.md).

## Final manuscript

The two-page illustrated manuscript was compiled twice cleanly. Both pages of the frozen exact final version were individually visually inspected by the integration reviewer and the manuscript agent. The independent mathematical/source reviewer also inspected both pages of the immediately previous exact version (the only final change was the explicit AI disclosure section heading, with the text unchanged). No issue remained.

- TeX SHA-256: 0174c679a8208d09b5de3c48dfc4aa61a256a46c5926561f36b558624d1637d9
- PDF SHA-256: e130dd95489351febca390b06d879b7b986041e2c861a926ea3c8f4f046e8d17
