# Sharp first-order saturation for an edge-ordered diamond

**Source:** [Bošković–Keszegh, Figure 1](https://doi.org/10.37236/13742).  
**Status:** Proved; checked in Lean.

## Statement and result

For the diamond with edge order $ab<ac<ad<bd<bc$, both saturation and semisaturation, under minimum or every-position insertion, are asymptotic to $n\log n/\log\log n$ with leading coefficient one. This is not an exact formula at finite $n$.

## Prior work

[Bošković and Keszegh](https://arxiv.org/html/2408.00457v2) obtained the $\Omega(n\sqrt{\log n})$ lower bound and the $O(n\log n/\log\log n)$ upper bound for $D_0$ (Corollaries 19 and 53; Theorems 23 and 54). The contribution here is the matching asymptotic with leading coefficient one for all four functions. This is the $D_0$ case of the [six-order classification](../edge_ordered_diamond_family/), not a second result about the same order.

## Verification and files

[Archived paper](https://github.com/73is37backwards/loose-ends/blob/fe60fc6a7b565488b662e4ff084632d71a43ce5a/problems/edge_ordered_diamond_d0/paper.pdf) · [Lean](lean/)
