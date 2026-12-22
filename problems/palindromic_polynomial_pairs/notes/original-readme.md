# Standalone verification notes

These notes describe the originally checked standalone package. For the integrated proof, use `lake build` at repository root; the current manuscript and script paths are linked from the problem README.

# Counterexample to the palindromic-pair conjecture

Ezerman, Meyer and Solé, *On Polynomial Pairs of Integers*, first submitted 29 October 2012 (arXiv:1210.7593), Journal of Integer Sequences 18 (2015), Article 15.3.5, Conjecture 4.

The pair `(78, 87542917)` refutes the conjecture. Its product reverses exactly to the product of the reversed factors, neither factor is itself palindromic, and their units digits multiply to 56, requiring a carry. The proof also gives infinitely many distinct counterexamples by separated decimal blocks. No minimality or result on the distinct Conjecture 11 is claimed.

- `paper.pdf`, `paper.tex`: complete one-page human-readable proof.
- `proof/Counterexample.lean`: literal rational digit-polynomial definition and reversal; `DecimalReverse.literal_counterexample`, `DecimalReverse.padded_counterexamples`, `DecimalReverse.unbounded_counterexamples`. Only standard axioms used; kernel arithmetic, no `native_decide`.
- `verification/lean-build.log`: fresh warning-as-error compilation.

Install pinned Lean using `elan`, then run `bash proof/verify.sh` in a network-enabled environment.
