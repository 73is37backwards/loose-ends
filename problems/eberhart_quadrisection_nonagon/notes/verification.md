# Verification

The source theorem uses actual compact convex subsets of the real plane and unordered pairs of unoriented perpendicular affine lines through an interior point. Boundary lines have zero two-dimensional Lebesgue measure. Precisely nine genuine extreme (indeed exposed) vertices are proved; this is not a polygon with artificial collinear vertices.

## Formal development

Pinned repository Lean 4.36.0 and exact Mathlib revision. All five modules built in repository layout with default elaborator limits (no `set_option maxHeartbeats` increases); all five were independently rebuilt cold from exact source with `-DwarningAsError=true` via `scripts/check.py`, without existing project proof artifacts. The full audit (`scripts/audit.lean`) covered all 164 owned declarations across all 5 modules: only the three standard axioms `propext`, `Classical.choice`, and `Quot.sound`, and `.github/check_axioms.py` verified all 6 headline theorems from `.github/axioms.lean`.

- `lean/CornerCuts.lean`: actual measurable square and clipped polygon sets, Fubini cut areas, confinement of two equal-area cuts, compactness.
- `lean/Nonagon.lean`: nine integer vertices, exact finite convex hull, exposed point identities, exact extreme set, nonempty interior.
- `lean/Crosses.lean`: quarter-turn preservation of Lebesgue area; old and new cuts entirely in the same open rotated quadrant; all four areas equal; perpendicular line parametrization, zero-measure lines, injectivity of unordered line pairs on the open slope interval.
- `lean/Area.lean`: union and boundary-null identities, exact nonagon area 504 and every quadrant area 126.
- `lean/main.lean`: actual `IsQuadrisection` relation and literal counterexample with infinitely many genuine quadrisections. The continuous parameter family is injective.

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

The original 2016 source, September 2026 restatement, and John Seamons's earlier Zenodo refutation of the $2n+1$ bound ([doi:10.5281/zenodo.23462455](https://doi.org/10.5281/zenodo.23462455), 20 October 2026, a convex integer pentagon with at least $7$ quadrisections) are documented in [priority.md](priority.md). The distinction between Seamons’s earlier refutation via at least seven cuts (without an exact count), our independent continuum refutation of finiteness itself, and Eberhart's unresolved near-regular clause is explicit.
