# Nontrivial balanced beta designs and perfect codes in odd graphs

**Source:** Bannai–Noda, *Some Bounds for the Number of Blocks III* (2016), §6, Problem 3 ([arXiv:1404.3821v2](https://arxiv.org/abs/1404.3821)); Godsil, *Problems in Algebraic Combinatorics* (1995), §9, p. 13 ([DOI 10.37236/1224](https://doi.org/10.37236/1224)).

**Status:** Proved for the nontrivial balanced case. Lean checks all new steps with explicit published analytic premises.

## Statement and result

A beta(R) design on a 2k-point ground set has k-subsets as blocks, maximum intersection d=k−2R, and covers every (k−1)-subset by a block meeting it in at least k−R points. We prove that no such design exists when d>0 and R≥2. The complementary-pair examples for d=0 and the known R=1 designs are not excluded.

The antipodal lift also gives the nonexistence of nontrivial perfect codes of every odd radius at least three in any odd graph. Even radii are already excluded by the 2026 theorem of Etzion, Zhang and Zhong on ordinary Johnson perfect codes. Together these settle the nontrivial radius-at-least-two question in Godsil's list. Radius one remains open in general.

## Prior work

The cases R≡2 mod 4 were known from Noda (2001); all even odd-graph radii follow from the recent ordinary Johnson theorem. The new proof adapts the localization and reciprocal-exponent strategy of Etzion–Zhang–Zhong, with distinct balanced-design quotient and prime-forcing arguments and separate small-radius proofs. No matching full proof of the remaining odd radii was located. Absolute priority is not asserted. See [Archived prior work](https://github.com/73is37backwards/loose-ends/blob/9076ae0c418c068df6aed7a87d6968b6651fdea8/problems/balanced_beta_designs/notes/priority.md).

## Verification and files

The explicit published premises are [Laurent, Corollary 2, Table 1](https://doi.org/10.4064/aa133-4-3) and [Axler, Theorem 4](https://math.colgate.edu/~integers/s52/s52.pdf), plus [Etzion–Zhang–Zhong](https://arxiv.org/abs/2609.23128v5) for the already-known even-radius conclusion. The current Lean source manifest is `lean-sources.sha256`.

- [Archived proof note](https://github.com/73is37backwards/loose-ends/blob/9076ae0c418c068df6aed7a87d6968b6651fdea8/problems/balanced_beta_designs/notes/proof.md) and [Lean entry point](lean/main.lean).
- [Independent exact checks](scripts/) and [Archived verification record](https://github.com/73is37backwards/loose-ends/blob/9076ae0c418c068df6aed7a87d6968b6651fdea8/problems/balanced_beta_designs/verification.md).
- Lean uses explicit hypotheses for Laurent's two-logarithm bound and Axler's short prime interval bound. The Godsil all-radii corollary additionally uses the published ordinary Johnson theorem for the already-known even branch. R=2,3,4 are also proved as standalone unconditional Lean theorems.
