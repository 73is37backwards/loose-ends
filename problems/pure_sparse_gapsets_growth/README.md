# Growth of pure sparse gapsets

**Source:** [Almeida Filho and Bernardini, *On pure κ-sparse gapsets* (2021 preprint; 2022 publication), Question 6.3](https://doi.org/10.1007/s00233-022-10254-w).\
**Status:** Proved. Asymptotic formula and both tabulated ratio limits proved; Lean deduction from the published stabilization theorem.

## Statement and result

Question 6.3 asks for properties of the sequence $g_w=|\mathcal G_{2w}(3w)|$, counting gapsets of genus $3w$ with maximum consecutive gap distance exactly $2w$ (OEIS A348619).

For every nonnegative integer $w$,

$$\left|g_w-\frac{(1+\sqrt2)^w}{\sqrt2}\right|\le 22538(50/21)^w.$$

Consequently $g_{w+1}/g_w\to 1+\sqrt2$ and $\sum_{j=0}^w g_j/g_w\to 1+1/\sqrt2$. These are the two ratios tabulated in the original article. The count passes, by the stabilization theorem, to gapsets of genus $4w+4$ with gap distance $3w+4$. Call $m$ the least positive integer outside such a gapset. The dominant subclass consists of those with exactly one gap after the step of length $3w+4$, that gap being larger than $2m$. It has exactly $2P_w-F_w$ members, where $P_w$ and $F_w$ denote Pell and Fibonacci numbers. Questions 6.1 and 6.2 are not resolved.

## Prior work

The proof uses the authors’ stabilization theorem (Theorem 5.1) as an explicit published input. [Almeida Filho and Vieira (2024)](https://arxiv.org/abs/2407.21563) study an adjacent sequence, OEIS A374773, rather than A348619.

## Verification and files

- [Archived paper](https://github.com/73is37backwards/loose-ends/blob/fe60fc6a7b565488b662e4ff084632d71a43ce5a/problems/pure_sparse_gapsets_growth/paper.pdf)
- [Lean development](lean/Main.lean) · [Archived verification](https://github.com/73is37backwards/loose-ends/blob/9076ae0c418c068df6aed7a87d6968b6651fdea8/problems/pure_sparse_gapsets_growth/verification.md)
- [Original article](https://doi.org/10.1007/s00233-022-10254-w) · [Preprint](https://arxiv.org/abs/2106.13296v3) · [OEIS A348619](https://oeis.org/A348619)
