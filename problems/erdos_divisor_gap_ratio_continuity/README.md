# Erdős–Tenenbaum: limiting laws of powered consecutive-divisor ratios

**Source:** [Erdős–Tenenbaum (1983), Theorem 1 and Proposition 1](https://doi.org/10.24033/bsmf.1981); [Erdős (1985), p. 63](https://old.renyi.hu/~p_erdos/1985-33.pdf).\
**Status:** Proved. Continuous limiting law and matching linear upper-end tails for every real power r > 0.

## Statement and result

Order the positive divisors of $n$ as $d_1<\cdots<d_{\tau(n)}$. For any fixed real $r>0$, the average $\tau(n)^{-1}\sum_{i<\tau(n)}(d_i/d_{i+1})^r$ has a continuous limiting distribution. The level counts converge at every real threshold.

The proof represents the complementary statistic as the integral of a one-sided exponential envelope. Inserting a previously absent prime decreases that statistic by a fixed positive fraction. The resulting infinite geometric-prime model and an antichain estimate exclude atoms.

For fixed $r>0$, the limiting proportion of integers with mean ratio at least $1-z$ is of order $z$ for $0<z<1$. This follows from the companion [matching linear bounds for dyadic occupancy](../tenenbaum_occupancy_linear_upper).

## Prior work

Erdős–Tenenbaum proved existence for bounded functions of consecutive-divisor ratios in 1983. Erdős's 1982 publication announces continuity for r = 1, while his 1985 proceedings contribution describes it as unproved; we make no priority claim for that special case. The present argument explicitly treats every positive real power.

## Verification and files

Lean proves the new continuity deduction from the published Erdős–Tenenbaum stopped smooth-part approximation and Hall–Tenenbaum small-ratio bound (1988, §4.6, left-closed bins). The linear upper-end bound also uses the quantitative reciprocal Mertens estimate.

[Archived paper](https://github.com/73is37backwards/loose-ends/blob/fe60fc6a7b565488b662e4ff084632d71a43ce5a/problems/erdos_divisor_gap_ratio_continuity/paper.pdf) · [Lean](lean/) · [Archived verification](https://github.com/73is37backwards/loose-ends/blob/9076ae0c418c068df6aed7a87d6968b6651fdea8/problems/erdos_divisor_gap_ratio_continuity/verification.md) · [Checks](scripts/)
