# Comparing linear forms on finite sets

**Source:** [Nathanson (2006), Problem 8](https://arxiv.org/abs/math/0604340), precisely formulated as [Nathanson (2008), Problem 9](https://arxiv.org/abs/0807.2073).  
**Status:** Proved.

## Statement and result

Let $f(x_1,\ldots,x_h)=\sum_i u_ix_i$ and $g(x_1,\ldots,x_h)=\sum_i w_ix_i$, with $h\ge3$ and all coefficients nonzero integers. If their coefficient lists are not proportional over the rationals up to a permutation, there are finite sets of positive integers $A,A'$ with

$$|f(A)|>|g(A)|,\qquad |f(A')|<|g(A')|.$$

Here $f(A)$ consists of all values obtained by choosing each variable in $A$, allowing repetitions. In the original problem both coefficient lists have gcd one, so equivalence means permutation and a global sign.

The stronger local theorem constructs, for every sufficiently large prime $p$, a set $B\subseteq\mathbb F_p$ such that $f(B)=\mathbb F_p$ and $1\notin g(B)$. The Chinese remainder theorem then gives the integer witnesses.

## Prior work

The binary case was settled by [Nathanson et al. (2007)](https://arxiv.org/abs/math/0701001). The sign-only case follows from [Iyer et al. (2012), Theorem 2.2](https://arxiv.org/abs/1108.4500). [Nathanson (2018)](https://doi.org/10.1016/j.jnt.2017.08.006) proves modular comparison under different, restricted subset-sum hypotheses.

The result answers the directed comparison in Problem 9; it does not claim the separate equal-cardinality condition for nontrivial sets in the 2007 paper's broader Problem 3.

## Verification and files

[Archived paper](https://github.com/73is37backwards/loose-ends/blob/fe60fc6a7b565488b662e4ff084632d71a43ce5a/problems/nathanson_linear_forms_comparison/paper.pdf) · [Lean](lean/) · [Archived verification](https://github.com/73is37backwards/loose-ends/blob/9076ae0c418c068df6aed7a87d6968b6651fdea8/problems/nathanson_linear_forms_comparison/verification.md)
