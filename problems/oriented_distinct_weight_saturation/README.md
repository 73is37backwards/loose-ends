# Linear oriented saturation for distinct weights on prime tournaments

**Source:** [Bošković–Keszegh, Question 4.4](https://arxiv.org/abs/2610.18600v1).  
**Status:** Proved for prime bases with distinct weights; Lean plus external substructure results.

## Statement and result

Replace the vertices of a prime tournament of order at least three by independent sets of pairwise distinct positive sizes and add a disjoint arc. The saturation number grows linearly. If the sizes sum to $r$, every $n$-vertex saturated host has at least $(n-1)/2$ arcs and one has at most $rn$ arcs for $n\ge r$.

## Prior work

Our [directed-triangle page](../oriented_weighted_triangle_saturation/) already covers triangles with all weights at least two. The general case uses the prime-subtournament theorems of Ehrenfeucht–Rozenberg and Belkhechine–Boudabbous ([arXiv:1007.3049](https://arxiv.org/abs/1007.3049)). They are cited, not formalized: Lean checks the bounds from the structure that they provide.

## Verification and files

The written classification bridge for the explicit Lean certificate uses the two-vertex extension theorem and even-order deletion result in [Belkhechine–Boudabbous, Proposition 2 and Corollary 1](https://arxiv.org/pdf/1007.3049); those inputs are not formalized.

[Earlier two-card paper (archived)](https://github.com/73is37backwards/loose-ends/blob/fe60fc6a7b565488b662e4ff084632d71a43ce5a/problems/oriented_distinct_weight_saturation/paper.pdf) · [Earlier Lean proof](lean/main.lean) · [All-prime paper (archived)](https://github.com/73is37backwards/loose-ends/blob/fe60fc6a7b565488b662e4ff084632d71a43ce5a/problems/oriented_distinct_weight_saturation/all-prime-paper.pdf) · [Lean theorem](lean/all_prime.lean)
