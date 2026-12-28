# Almost-all comparisons of binary forms

**Source:** [Nathanson (2006), Problem 7](https://arxiv.org/abs/math/0604340v2).\
**Status:** Partial. Complete classification for the almost-all interpretation under uniform subset sampling.

## Statement and result

For distinct normalized binary forms $f(x,y)=ux+vy$ and $g(x,y)=ax+by$, with $A$ uniformly sampled from the subsets of $\lbrace 0,\ldots,N\rbrace$, let $f(A)=\lbrace f(x,y):x,y\in A\rbrace$ (allowing repetitions).

The probability that $|f(A)|>|g(A)|$ tends to one exactly when $u+|v|>a+|b|$. It tends to zero when the inequality of the coefficient weights is reversed. At equal weights, both strict comparisons have a positive lower bound on their probabilities for every sufficiently large $N$.

This completes the almost-all classification in the stated model, not the exact majority comparison for equal weights or a classification under other counting measures.

## Prior work

[Martin and O'Bryant (2007)](https://doi.org/10.1090/crmp/043/16) proved that both strict comparisons have positive proportion for sums and differences, and developed the method of fixing the endpoints. The result here covers arbitrary normalized forms and has theirs as a known special case. When the coefficient weights differ, the comparison also follows from [Hegarty and Miller (2009)](https://arxiv.org/abs/0707.3417), Theorems 1.1 and 3.1: a sparser random subset of $A$ already gives almost every possible value of $f$. The contribution here is the case of equal weights.

## Verification and files

[Archived paper](https://github.com/73is37backwards/loose-ends/blob/fe60fc6a7b565488b662e4ff084632d71a43ce5a/problems/nathanson_binary_dense_comparison/paper.pdf) · [Lean](lean/Main.lean) · [Archived verification](https://github.com/73is37backwards/loose-ends/blob/9076ae0c418c068df6aed7a87d6968b6651fdea8/problems/nathanson_binary_dense_comparison/verification.md) · [Checker](scripts/check.py)
