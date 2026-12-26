# Verification record

References to this result's paper (its sections, lemmas and theorem numbers) are to the archived version: [paper.pdf](https://github.com/73is37backwards/loose-ends/blob/fe60fc6a7b565488b662e4ff084632d71a43ce5a/problems/steinerberger_sphere_sequence/paper.pdf).

## Exact statement and scope

The source distinguishes optimal fixed-size configurations from one sequence whose every prefix is optimal in order of magnitude; we address the latter construction question, not the separate greedy rule. The explicit `SphereSequence.point : ℕ → Sphere3` is injective, with `Sphere3` the real Euclidean unit sphere in dimension three. The identity `SphereSequence.I a = 2^(a+1)/(a+2)` is the actual normalized-sphere mean distance power. The quantified headline chooses this sequence before the exponent, and then a positive constant that can depend on that exponent, uniformly for every natural prefix length. At exponent one the literal existential formulation uses $4N^2/3-C\sqrt N$ and the ordinary Euclidean distance. No asymptotic or regularity premise about the sequence is hidden.

The lower bound showing this order cannot be improved and the Stolarsky cap discrepancy equivalence are classical published results, cited in the paper. We formally prove the new energy construction itself, including nonnegativity; no unformalized theorem is a hypothesis of the new headline.

| Component | Relevant verified declarations |
| :--- | :--- |
| Exact rational digital blocks | `DyadicSequence` declarations `parameter_injective`, `parameter_block`, `cellIndices_real_first_moment` |
| Exact partition and reflection of actual samples | `GridDigital.samples_partition`, `GridDigital.sampleProb_reflection` |
| Literal spherical charts, surface measure, derivatives | `ConeChart.sigma_radial`, `CubeCharts.baseChart_area`, `CubeCharts.chart_lipschitz`, `CubeCharts.chart_midpoint` |
| Injective spherical sequence | `point_injective`, `sum_sphere_cells` |
| Actual uniform and empirical block measures | `SphereCells.uniform_mixture`, `empirical_mixture`, `SphereCells.uniformCell_reflection` |
| Finite-difference interaction bounds | `fdList_bound`, `pair_power_bound`, `chart_weighted_pair_bound` |
| Exact geometric cap counts and shell bound | `BlockCount.block_interaction_bound`, `SphereCells.actual_block_bound` |
| Actual energy and negative type for all exponents | `spherical_potential`, `empirical_defect`, `sphere_negative_type`, `defect_triangle` |
| All-prefix assembly | `normalized_block_bound`, `prefix_energy_of_normalized_blocks`, `optimal_prefixes` |
| Every prefix separation and covering | `quasi_uniform_prefixes` |
| Complete simultaneous and original distance theorems | `explicit_optimal_sphere_sequence`, `steinerberger15` |

Unless a subnamespace is shown, all names above are within `SphereSequence`. Every component is about actual measures, finite sums, real arithmetic or metric geometry; there is no axiom-only or sorry-containing analytic bridge.

## Independent checked build

Repository pin: Lean 4.36.0, mathlib revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. Full repository-layout build for the 35 new source modules passed. A separate dependency-closed cold rebuild of those 35 modules succeeded with warning-as-error, using only the pinned Mathlib caches and the checked compiled distance-variance dependency. A complete `Lean.collectAxioms` environment scan of all 844 declarations owned by these 35 modules found only the standard axioms `propext`, `Classical.choice`, and `Quot.sound`. No `sorry`, `admit`, `native_decide`, additional axioms, or unformalized external mathematical hypotheses are used.

The 26 transitive support modules were previously checked within the distance-variance development (commit `22ce284066b6098c4cf8eb937065244a617495be`). They were relocated unchanged except for import paths into `lean/Support/` after an earlier matching distance-variance result was identified. They remain necessary dependencies, not separate novelty claims. Repository-level CI checks the moved modules and headline axioms. A fresh dependency-closed, warning-as-error local build of all 61 modules (35 original plus 26 support) passed on 25 December 2026 after the move; the all-owner kernel audit checked 1,348 declarations, finding only `propext`, `Classical.choice`, and `Quot.sound`.

Reproduce from repository root:

```sh
lake build problems.steinerberger_sphere_sequence.lean.main
lake env python3 problems/steinerberger_sphere_sequence/scripts/check.py
lake env lean problems/steinerberger_sphere_sequence/scripts/audit.lean
python3 problems/steinerberger_sphere_sequence/scripts/check_sequence.py
# Optional numerical diagnostics, requiring numpy:
python3 problems/steinerberger_sphere_sequence/scripts/check_sequence.py --energy
```

The standalone check copies the source closure, including all 26 support modules, into a fresh root and isolates it from the repository's existing build outputs. The all-owner audit rejects unexpected axioms by declaration and module name.

## Additional finite checks

The Python checker independently computes the shifted and folded digit-reversal construction with exact rational arithmetic. It checked the first 50,000 parameters for injectivity and strict interior location; 63 aligned blocks (including large nonzero block indices) and 49,149 cells for precisely four distinct points and both affine means exactly. Three deliberately wrong constructions are rejected: removing the shift, removing the fold, and duplicating one coordinate. Optional floating-point norm/face and energy diagnostics for prefix lengths up to 4096 and exponents 0.5, 1, 1.5 are not proofs and are not used in Lean.

Two independent mathematical reviewers reconstructed the proof and audited the final assembly, including all quantifiers and genuine analytic and measure interfaces, and found no outstanding mathematical objection. A bounded independent literature and repository search is recorded in [priority.md](priority.md); no absolute priority certification is claimed.

## Independent review

The external lower bounds and cap identity are explicitly distinguished from the formalized energy theorem. Independent review of the paper and the final Lean headline chain passed. The reviewer rederived the chart change of variables, reflected block property, signed binomial kernel, finite-difference expansion, derivative normalization, cap and dyadic-ring estimates, all-prefix quantifiers, and cap-discrepancy factor.

The optional geometric strengthening uses the very same explicit sequence. Every nonempty prefix is uniformly separated and covering at order $N^{-1/2}$; the exact four added modules were cold rebuilt with the complete development. The geometric proof uses the folded digital lattice, inverse-chart bounds, quantitative face gaps and exact closed-grid covering, including seam points. It was independently mathematically reviewed. No additional unformalized geometry premise is imposed.
