# Trailing zeros of factorials: square-free counterexample

**Source:** [Oller-Marcén–Grau, Conjecture 2 (2010), journal Conjecture 26 (2011)](https://arxiv.org/abs/1002.4175).\
**Status:** Already known; proved again here and checked in Lean. Refuted.

## Statement and result

Let $Z_b(n)$ count the trailing zeros of $n!$ in base $b$, and let $\theta(b)=\lim Z_b(n)/n$. The conjecture says that for square-free $b$, the difference $\lfloor\theta(b)b^k\rfloor-Z_b(b^k)$ has at most $\lfloor\log_b k+1\rfloor$ digits in base $b$.

Take $b=2310$ and $k=2309$. The base-eleven digit sum of $2310^{2309}$ is 25700, and the difference is 2570. It is 2569 if $\theta(b)b^k$ is instead read off the first $k$ digits of the nonterminating base-$b$ expansion of $\theta(b)$. Both numbers have two base-2310 digits, while the conjecture allows one.

## Prior work

Legendre’s formula and the source’s limiting coefficient are standard. [Yufeng Liu (30 November 2026)](https://github.com/wray-lee/oeis-conjectures-lean/commit/dfd308e067fa2763f3d13b471b961c3f04c72f0c) refuted the conjecture with the same base and exponent, under both conventions, and checked it in Lean; a [note](https://doi.org/10.5281/zenodo.24729099) followed on 1 December. This page came later, on 22 December. The distinct conjecture counting unequal digits is not addressed.

## Verification and files

[Archived paper](https://github.com/73is37backwards/loose-ends/blob/fe60fc6a7b565488b662e4ff084632d71a43ce5a/problems/oller_grau_trailing_zeros/paper.pdf) · [Lean](lean/) · [Archived technical notes and original checked sources](https://github.com/73is37backwards/loose-ends/tree/9076ae0c418c068df6aed7a87d6968b6651fdea8/problems/oller_grau_trailing_zeros/notes) · [Checks](scripts/)
