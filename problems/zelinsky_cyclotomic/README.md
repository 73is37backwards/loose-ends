# Relative divisor counts: cyclotomic products and Muttika's hypotheses

**Source:** [Muttika, Hypotheses 2.1–2.2 (2023)](https://dspace.ut.ee/bitstreams/df20b790-5ecb-488b-99e6-202b65ac8a7a/download), pp. 10–11; [Abel–Lauer–Redi (2021)](https://doi.org/10.12697/ACUTM.2021.25.07), Section 6.\
**Status:** Refuted; both 2023 hypotheses. Complete classification of finite cyclotomic products and a general finite-support obstruction.

## Statement and result

Let $\tau(n)$ count positive divisors. Muttika asked whether a nontrivial solution to $\tau(n)\mid Q(n)$, for an integral polynomial with $|Q(0)Q(1)|=1$, guarantees one of the form $2^a3^b$ with positive even exponents, or with exponents one less than distinct primes greater than 3.

For $Q=\Phi_{292}\Phi_{365}$ there are infinitely many solutions but none of those forms. An explicit witness is $3^{72}5^{6570}$.

The archived paper classifies all finite cyclotomic products, including repetitions. More strongly, no fixed finite set of prime bases suffices to find nontrivial solutions for every type-II polynomial (one with $|Q(0)Q(1)|=1$), even when infinitely many solutions exist.

## Prior work

[Zelinsky (2002), Theorem 54](https://cs.uwaterloo.ca/journals/JIS/VOL5/Zelinsky/zelinsky9.pdf) asserted the universal claim; the 2021 paper identified the proof gap, established the positive prime-power cases and reported only a bounded search for the quadratic $X^2-X+1$. Muttika's p. 4 footnote mentions an unspecified negative class in a paper then in preparation; we do not claim priority over it. The general non-cyclotomic classification remains outside the result.

## Verification and files

- [Archived paper](https://github.com/73is37backwards/loose-ends/blob/fe60fc6a7b565488b662e4ff084632d71a43ce5a/problems/zelinsky_cyclotomic/paper.pdf).
- [Lean formalisation](lean/): exact refutations and classification.
- [Reproducible checks](scripts/check.py) and [Archived verification record](https://github.com/73is37backwards/loose-ends/blob/9076ae0c418c068df6aed7a87d6968b6651fdea8/problems/zelinsky_cyclotomic/verification.md).
