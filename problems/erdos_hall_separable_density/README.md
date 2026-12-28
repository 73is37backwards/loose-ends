# Erdős–Hall: density of separable integers

**Source:** Erdős and Hall, [*On some unconventional problems on the divisors of integers*](https://www.renyi.hu/~p_erdos/1978-26.pdf), 1978, pp. 481–482.

**Status:** Proof of the density-zero assertion.

## Statement and result

Two positive integers interlock if between every two distinct divisors greater than one of either integer there is a divisor of the other. An integer is separable if it has an interlocking partner. Let $A(x)$ count separable integers up to $x$.

We prove $A(x)=o(x)$. This holds for the modern definition above, which is at least as permissive as the original formulation. The proof separates partners with equal and unequal divisor counts. The former are ruled out for almost all integers by divisor concentration; the latter by two large gaps forcing incompatible divisor counts.

## Prior work

Erdős and Hall established a lower bound proportional to $x/\log\log x$. [Cambie and van Doorn (2026), §1](https://arxiv.org/abs/2510.19727v2) resolved two other separability conjectures and stated that the density question remained open. The proof uses the published divisor-concentration theorem of Maier and Tenenbaum (2009) and classical Mertens estimates for primes. [Alexey Kravatskiy’s later proof](https://github.com/alexlegeartis/MathNotSlop/blob/20bd05a30d89438d80515230db75a360cef1c046/results/number-theory/erdos-hall-separable-density/proof.md) appeared on 26 December 2026, after [our PR of 22 December](https://github.com/73is37backwards/loose-ends/pull/63); it proves the same density-zero assertion.

## Verification and files

The explicit premises are [Maier–Tenenbaum (2009), Theorem 1.4](https://doi.org/10.1017/S0305004109002631) and the weighted sum, reciprocal sum and product estimates of [Mertens (1874)](https://doi.org/10.1515/crll.1874.78.46).

- [Archived paper](https://github.com/73is37backwards/loose-ends/blob/fe60fc6a7b565488b662e4ff084632d71a43ce5a/problems/erdos_hall_separable_density/paper.pdf)
- [Lean](lean/) verifies the deduction from the explicitly stated published analytic inputs; those external analytic theorems are not re-proved in Lean.
- [Archived verification record](https://github.com/73is37backwards/loose-ends/blob/9076ae0c418c068df6aed7a87d6968b6651fdea8/problems/erdos_hall_separable_density/verification.md) · [Independent checks](scripts/check.py)
