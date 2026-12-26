# Standalone verification notes

These notes describe the originally checked standalone package. For the integrated proof, use `lake build` at repository root; the current script paths are linked from the problem README. Archived paper: [paper.pdf](https://github.com/73is37backwards/loose-ends/blob/fe60fc6a7b565488b662e4ff084632d71a43ce5a/problems/nathanson_product_intersections/paper.pdf).

# When powers commute with decreasing intersections

An intrinsic necessary-and-sufficient criterion for Nathanson’s Problem 10 (Problem 8 in version 2)
(arXiv:2604.04781v3), and a cancellative-semigroup exclusion.

- `lean/`: independently executable formal proofs for Lean 4.36.0, using
  the Lean core only (no Mathlib dependency).

The standalone package used `bash lean/verify.sh` to print the axiom dependencies of the principal results. In the integrated repository, run `lake build` and `lake env lean .github/axioms.lean` from the repository root. With Lean 4.36.0, they are
only `propext`, `Classical.choice`, and `Quot.sound`.

The main results are `ProductIntersection.problem8_characterization`,
`ProductIntersection.exact_problem10_windows`,
`ProductIntersection.cancellative_equivalence`, and
`ProductIntersection.no_cancellative_problem8`.

The result is a classification by finite local dependence / minimal supports,
not by isomorphism types. No claim of absolute publication priority is made.
