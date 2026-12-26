# Standalone verification notes

These notes describe the originally checked standalone package. For the integrated proof, use `lake build` at repository root; the current script paths are linked from the problem README. Archived paper: [paper.pdf](https://github.com/73is37backwards/loose-ends/blob/fe60fc6a7b565488b662e4ff084632d71a43ce5a/problems/lifted_zero_sum_prime_powers/paper.pdf).

# Sharp lifted zero-sum constants for prime-power moduli

**Theorem.** For every prime p, every e ≥ 1 and every r ≥ 1, set q = p^e. Among any 2r(q−1)+1 integer r-vectors, each individually nonzero modulo q, some nonempty subset has a sum divisible by q in every coordinate but not by q² in at least one coordinate. The threshold is sharp.

Equivalently, w_r(p^e) = 2r(p^e−1)+1. This settles the prime-power part of Li–Ling–Sun–Zhu Question 3.1 uniformly in the dimension, not just rank two. The unrestricted-length condition is essential: this is not the fixed-length s_r(n) problem. Mixed composite moduli remain open.

## Artifacts

- `proof/`: eleven Lean modules in dependency order; `PrimeExact.lean` proves `PrimeLift.sharp_prime_power` as a literal `IsLeast` threshold for integer vectors, actual nonempty indexed subsets, and coordinatewise divisibility. It includes both the forcing upper bound and the sharp lower witness.
- `lean-verification.log`: fresh, warning-as-error compilation, including axiom reports. No sorry, admit, native_decide, or custom axiom. The main theorem uses only `propext`, `Classical.choice`, and `Quot.sound`.
- `check.py` and `check.log`: 25 sharp lower witnesses, 500 threshold checks, 300 nilpotency checks and 300 maximal-adjustment checks. This is supplementary to the proof, not an exhaustive proof of the theorem.

For reproduction, use Lean 4.36.0 and the Mathlib revision in `proof/lake-manifest.json`. From `proof/`, run `lake exe cache get` (first-time setup) and `./verify.sh`. The proof imports only Mathlib and the other listed modules, not any external additive-basis theorem.

## Prior results

- Z.-W. Sun, [On zero-sum problems of new types](https://arxiv.org/abs/2606.18234v5), Definition 1.2 and Conjecture 1.1(ii); rank one previously solved.
- Y. Li, S. Ling, Z. Sun, S. Zhu, [Proofs and disproofs of some conjectures on zero-sum problems of new types](https://arxiv.org/abs/2610.19965v1), Lemma 3.1 (general lower bound), Theorem 1.2 (binary and rank-two families), Question 3.1 (general equality).
- L. M. Ayre, [Lifted zero sums in rank two at prime powers](https://github.com/LuminaBench/solved-conjectures/tree/main/solves/rank-two-prime-power), 28 November 2026, previously proves rank two at prime powers p ≥ 5.
- AFTD, [OP-259](https://rainwangphy.github.io/aftd-platform/blog/2026-11-07-op-259/), 7 November 2026, proves w_3(3)=13.

A literature screen on 22 December 2026 found no matching all-rank prime-power theorem. This is not a guarantee of absolute priority. The coset obstruction is adapted from Li–Ling–Sun–Zhu Lemma 3.2(i). The new step is the signed maximal-subsequence adjustment and the nilpotent product bound, rather than the earlier rank-two-specific coefficient detectors.
