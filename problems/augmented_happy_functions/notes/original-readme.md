# Standalone verification notes

These notes describe the originally checked standalone package. For the integrated proof, use `lake build` at repository root; the current script paths are linked from the problem README. Archived paper: [paper.pdf](https://github.com/73is37backwards/loose-ends/blob/fe60fc6a7b565488b662e4ff084632d71a43ce5a/problems/augmented_happy_functions/paper.pdf).

# Consecutive attracted integers for augmented happy functions

Full solution to Conjecture 3.3 of Baker Swart, Beck, Crook, Eubanks-Turner, Grundman, Mei and Zack, *Augmented generalized happy functions*, Rocky Mountain J. Math. 47(2) (2017), 403–417; arXiv:1410.0297v2. This was Conjecture 2.3 in the preprint posted 1 October 2014.

For every odd base `b >= 3` and positive odd `c`, iterate the function `S(b,c,n) = c + sum(digit^2)` using the base-`b` digits of `n`. For every positive periodic point `u` and every positive length `N`, there are `N` consecutive positive integers each of which eventually reaches `u`. Equivalently, any finite set has a translate all of whose elements enter any prescribed cycle after a common number of steps. The proof is elementary; the original authors' digit-merging and backward-transfer techniques are credited explicitly.

## Files

- `proof/`: Lean 4.36 proof from the literal `Nat.digits` definition. Main theorems: `Happy.swart_beck_conjecture` and `Happy.finite_cycle_good` in `HappyConjecture.lean`; no nonstandard axioms.
- `verification/`: fresh Lean log and exact finite checks of 6,552 pair reductions and 4,200 digit constructions.

Install pinned Lean using `elan`, then run `bash proof/verify.sh` in a network-enabled environment. Run `python verification/check.py` for the supplementary exact finite checks. The finite computations are not used in the proof.
