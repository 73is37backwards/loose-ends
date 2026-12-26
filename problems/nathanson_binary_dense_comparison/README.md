# Almost-all comparisons of binary forms

**Source:** [Nathanson (2006), Problem 7](https://arxiv.org/abs/math/0604340v2).  
**Status:** Complete classification for the almost-all interpretation under uniform subset sampling.

## Statement and result

For distinct normalized binary forms $f(x,y)=ux+vy$ and $g(x,y)=ax+by$, with $A$ uniformly sampled from the subsets of $\{0,\ldots,N\}$, let $f(A)=\{f(x,y):x,y\in A\}$ (allowing repetitions).

The probability that $|f(A)|>|g(A)|$ tends to one exactly when $u+|v|>a+|b|$. It tends to zero when the inequality of the coefficient weights is reversed. At equal weights, both strict comparisons have a positive lower bound on their probabilities for every sufficiently large $N$.

This completes the almost-all classification in the stated model, not the exact majority comparison for equal weights or a classification under other counting measures.

## Verification

[Archived paper](https://github.com/73is37backwards/loose-ends/blob/fe60fc6a7b565488b662e4ff084632d71a43ce5a/problems/nathanson_binary_dense_comparison/paper.pdf) · [Lean](lean/Main.lean) · [Verification](verification.md) · [Checker](scripts/check.py)
