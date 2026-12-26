# Verification record

## Scope and prior work

- Original question: Erdős and Hall, [*On some unconventional problems on the divisors of integers*](https://www.renyi.hu/~p_erdos/1978-26.pdf), J. Austral. Math. Soc. A 25 (1978), 479–485, pp. 481–482, [DOI](https://doi.org/10.1017/S1446788700021455). They ask whether the number of separable integers below x is o(x). The original convention exempts the first unavoidable gap involving 1; the modern definition exempts all pairs involving 1. Thus the original separable integers are included in the class treated here. Counting n < x rather than n ≤ x changes the count by at most one.
- Closest work: [Cambie–van Doorn, arXiv:2510.19727v2](https://arxiv.org/abs/2510.19727v2), May 21, 2026, Introduction, explicitly identifies the density question as open. Its Lemma 1 supplies the basic divisor-count restriction. Its [associated Lean file](https://github.com/Woett/Lean-files/blob/main/Erd%C5%91sHall.lean) treats the powers-of-two and primorial results, not the general density question.
- Priority: searches for the exact density statement and interlocking/separable-divisor variants, the recent literature, public problem registries and formalizations did not identify a previous solution. This is a bounded literature search, not a guarantee of priority. On 26 December 2026 we checked that [our PR](https://github.com/73is37backwards/loose-ends/pull/63) opened on 22 December at 14:45 UTC and that [Kravatskiy’s proof of the same assertion](https://github.com/alexlegeartis/MathNotSlop/blob/20bd05a30d89438d80515230db75a360cef1c046/results/number-theory/erdos-hall-separable-density/proof.md) appeared on 26 December at 08:50 UTC.
- Result: the density-zero assertion for the full modern class. No asymptotic equivalent or improved quantitative upper bound is claimed.

## Mathematical review

The complete deduction was reconstructed independently from the six-page manuscript, including both orders of the alternating lists, complement ranks, the strict smooth-part gap inequalities, parity, nested complementary prime supports, the finite product probability argument and transfer to natural density. The final revision narrowed Lemma 2 to the precise inequality used by the formal proof. A second review rechecked the revised lemma and the density argument. No unresolved mathematical objection remains.

## Formal statement correspondence

The proof file imports the modules in this directory. The elementary deductions are kernel-checked; the following *published* external results are explicit theorem premises, not custom axioms:

- `MTInput` in [Endpoint.lean](lean/Endpoint.lean): each fixed threshold for the maximum count of divisors in a closed logarithmic window of length 1 has a density-zero exceptional set. This follows from Maier and Tenenbaum, *On the normal concentration of divisors, 2*, Math. Proc. Cambridge Philos. Soc. 147 (2009), 513–540, Theorem 1.4, [DOI](https://doi.org/10.1017/S0305004109002631), [author PDF](https://tenenb.perso.math.cnrs.fr/PPP/Delta(n)2.pdf). Their half-open window is contained in the closed window, and their lower bound tends to infinity for a density-one set. [Original.lean](lean/Original.lean) proves this implication from `MaierTenenbaumBound`, the form of their bound with one fixed positive exponent.
- `MertensWeighted` in [PrimeEstimates.lean](lean/PrimeEstimates.lean): bounded-error weighted prime sum (sum of log p/p equals log Y + O(1)).
- `MertensRecip`, `MertensProd` in [Mertens.lean](lean/Mertens.lean): the reciprocal-prime sum minus log log Y converges to a constant; the product of (1−1/p) multiplied by log Y converges to a positive constant. These are classical consequences of Mertens, *Ein Beitrag zur analytischen Zahlentheorie*, J. Reine Angew. Math. 78 (1874), 46–62, [DOI](https://doi.org/10.1515/crll.1874.78.46). The manuscript also derives the required block product limit from the reciprocal sum.

| Manuscript | Formalization |
| :--- | :--- |
| Definition of interlocking and divisor counts | `Interlock`, `tau`, `separable` in Alternation and Endpoint |
| Lemma 1 (disjointness, alternation and rank counts) | `common_divisor_one`, `unique_gap`, `tau_cases`, `countLe_of_tau_smaller`, `countLe_of_tau_larger` |
| Lemma 2 (equal-count obstruction) | `equal_tau_cluster` (exact numerical inequality) |
| Section 3 (density consequence) | `equal_partner_not_largeDelta`, `logWindow_card_bound`, `rough_hasDensity`, `separable_density_reduction` |
| Lemmas 3 and 4 (smooth parts and the double-gap obstruction) | `smooth_gap_card`, `odd_smooth_gap_card`, `doubleGap_of_factorization`, `unequal_tau_impossible` |
| Section 5 (finite product model and density-one statement) | CRT, Periodic, Blocks, Past, PrimeModel, Success, GoodBlock, ModelBridge, Schedule, PrimeEstimates; `doubleGap_hasDensity_one` |
| Theorem 1 (general density zero) | `ErdosHall.erdos_hall_separable_density`, `ErdosHall.erdos_hall_A_ratio`, `ErdosHall.erdos_hall_A_littleO` |
| The 1978 definition is covered by the modern one; original question with cutoff n < x | `separable_of_separable1978`, `ErdosHall.erdos_hall_1978_littleO` |

`HasDensity` in Density counts positive integers at most a natural-number cutoff and takes a limit at infinity. The RealCutoff module proves literal membership with a real cutoff and transfers this limit using the floor. Paper.lean then proves the exact ratio and little-o statements for the real counting function. The final theorem includes all positive integers and all positive interlocking partners, with no restriction on their size or divisor counts.

## Independent checks

Run `python3 scripts/check.py` from this problem's directory. The checker is independent of Lean and is a finite sanity check, not the proof. It passed:

- 5,218 literal interlocking pairs within the bounded search (4,652 equal, 566 unequal divisor counts).
- 66 smooth-part crossing chains and 8 small-gap cases; one explicit double-gap factorization.
- 44,100 CRT residue classes over 81 exponent patterns; deliberately wrong controls rejected.

An additional independent bounded stress test of integers and partners at most 1,600 found 24,484 ordered interlocking pairs, including 22,958 equal-count pairs; 49,204 full-width inequalities, 5,143 unequal-count rank checks, and 133,398 smooth-part gap checks all passed.

## Reproducibility

See [paper.tex (archived)](https://github.com/73is37backwards/loose-ends/blob/fe60fc6a7b565488b662e4ff084632d71a43ce5a/problems/erdos_hall_separable_density/paper.tex) and [paper.pdf (archived)](https://github.com/73is37backwards/loose-ends/blob/fe60fc6a7b565488b662e4ff084632d71a43ce5a/problems/erdos_hall_separable_density/paper.pdf). Lean uses the repository-pinned Lean and Mathlib v4.36.0. All new repository-qualified modules compile with warnings treated as errors, and the 13 audited declarations depend only on `propext`, `Classical.choice`, and `Quot.sound`. The external mathematical assumptions are parameters of the final theorem, not axioms added to Lean.
