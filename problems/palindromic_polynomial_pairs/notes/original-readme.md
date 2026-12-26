# Standalone verification notes

These notes describe the originally checked standalone package. For the integrated proof, use `lake build` at repository root; the current script paths are linked from the problem README. Archived paper: [paper.pdf](https://github.com/73is37backwards/loose-ends/blob/fe60fc6a7b565488b662e4ff084632d71a43ce5a/problems/palindromic_polynomial_pairs/paper.pdf).

# Counterexample to the palindromic-pair conjecture

Ezerman, Meyer and Solé, *On Polynomial Pairs of Integers*, first submitted 29 October 2012 (arXiv:1210.7593), Journal of Integer Sequences 18 (2015), Article 15.3.5, Conjecture 4.

The pair `(78, 87542917)` is an alternative counterexample to the conjecture, previously refuted by [Ayre](https://github.com/LuminaBench/solved-conjectures/blob/51754c6af44ad956614d406ef3183cb160dbccaf/solves/decimal-reversal-carries/paper.tex) on 3 December 2026. Its product reverses exactly to the product of the reversed factors, neither factor is itself palindromic, and their units digits multiply to 56, requiring a carry. The proof also gives infinitely many distinct counterexamples by separated decimal blocks. No minimality or result on the distinct Conjecture 11 is claimed.

- The standalone `proof/Counterexample.lean` is now integrated in `../lean/`: literal rational digit-polynomial definition and reversal; `DecimalReverse.literal_counterexample`, `DecimalReverse.padded_counterexamples`, `DecimalReverse.unbounded_counterexamples`. Only standard axioms used; kernel arithmetic, no `native_decide`.
- `lean-build.log`: archived standalone warning-as-error compilation.

The original standalone verification command was `bash proof/verify.sh`. In the integrated repository, run `lake build` and `lake env lean .github/axioms.lean` at the repository root.
