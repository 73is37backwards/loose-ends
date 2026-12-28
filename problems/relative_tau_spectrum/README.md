# Prescribed relative divisor counts

**Source:** [Abel–Lauer–Redi (2021), Open Problems 2 and 3, p. 117](https://doi.org/10.12697/ACUTM.2021.25.07).\
**Status:** Proved. Exact spectrum-membership criterion and constructive parametrisation; explicit cyclotomic-product spectrum.

## Statement and result

For an arbitrary integer polynomial $Q$ and positive divisor count $T$, decide whether any positive integer $n$ has $\tau(n)=T$ and $T\mid Q(n)$. We give a finite criterion, decide whether its solution set is finite or infinite, and parametrise every solution by finite prime-class templates for each $T$. For products of cyclotomic polynomials, including repeated factors, an explicit prime-by-prime rule replaces the residue search. This is an effective answer to Problems 2 and 3, not a closed-form description for every polynomial or a solution to Problem 1.

## Prior work

[Colton (1999), Theorem 5](https://cs.uwaterloo.ca/journals/JIS/colton/joisol.html) treated $Q=X$. Abel–Lauer–Redi, Proposition 1, established fixed-count infinitude from coprime witnesses. [Muttika (2023), Theorem 3.1](https://dspace.ut.ee/bitstreams/df20b790-5ecb-488b-99e6-202b65ac8a7a/download) treated a restricted two-prime form. The criterion here covers arbitrary coefficients and counts. See the [earlier cyclotomic classification](../zelinsky_cyclotomic/) for the existence question in that family.

## Verification and files

- [Archived paper](https://github.com/73is37backwards/loose-ends/blob/fe60fc6a7b565488b662e4ff084632d71a43ce5a/problems/relative_tau_spectrum/paper.pdf)
- [Lean proof](lean/) — exact decision, finite/infinite criterion, parametrisation and cyclotomic rule, without external axioms.
- [Independent checks](scripts/) · [Archived verification record](https://github.com/73is37backwards/loose-ends/blob/9076ae0c418c068df6aed7a87d6968b6651fdea8/problems/relative_tau_spectrum/verification.md).
