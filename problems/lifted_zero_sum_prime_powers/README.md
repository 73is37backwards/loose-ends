# Sharp lifted zero-sum constants at prime powers

**Source:** [Li–Ling–Sun–Zhu, Question 3.1](https://arxiv.org/abs/2610.19965v1).  
**Status:** Partial; all ranks and prime powers proved.

## Statement and result

For prime $p$, $e,r\ge1$, the unrestricted-length lifted zero-sum threshold is $w_r(p^e)=2r(p^e-1)+1$. The formal statement uses integer vectors and nonempty indexed subsets; it includes both the forcing upper bound and the sharp example. Moduli with several distinct prime factors are not covered.

## Prior work

Prior rank-one and binary/rank-two cases are credited, including [Ayre’s rank-two prime-power proof](https://github.com/LuminaBench/solved-conjectures/tree/main/solves/rank-two-prime-power) and [AFTD OP-259](https://rainwangphy.github.io/aftd-platform/blog/2026-11-07-op-259/). A literature screen located no matching earlier result within this scope; priority is not guaranteed.

## Verification and files

Lean checks the exact threshold for every rank and prime power, both the upper bound and the sharp example.

[Archived paper](https://github.com/73is37backwards/loose-ends/blob/fe60fc6a7b565488b662e4ff084632d71a43ce5a/problems/lifted_zero_sum_prime_powers/paper.pdf) · [Lean](lean/) · [Technical notes and original checked sources](notes/) · [Checks](scripts/)
