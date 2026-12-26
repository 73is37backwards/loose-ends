# Linear oriented saturation for distinct weights on prime tournaments

**Source:** [Bošković–Keszegh, Question 4.4](https://arxiv.org/abs/2610.18600v1).  
**Status:** Proved for prime bases with distinct weights; Lean plus external substructure results.

## Statement and result

Replace the vertices of a prime tournament of order at least three by independent sets of pairwise distinct positive sizes and add a disjoint arc. The saturation number grows linearly. If the sizes sum to $r$, every $n$-vertex saturated host has at least $(n-1)/2$ arcs and one has at most $rn$ arcs for $n\ge r$.

## Prior work

The earlier result needed two prime vertex-deletion cards. Classical prime-subtournament theorems supply a structural certificate for the extension; Lean checks the bounds from that certificate.

## Verification and files

[Earlier two-card paper (archived)](https://github.com/73is37backwards/loose-ends/blob/fe60fc6a7b565488b662e4ff084632d71a43ce5a/problems/oriented_distinct_weight_saturation/paper.pdf) · [Earlier Lean proof](lean/main.lean) · [All-prime paper (archived)](https://github.com/73is37backwards/loose-ends/blob/fe60fc6a7b565488b662e4ff084632d71a43ce5a/problems/oriented_distinct_weight_saturation/all-prime-paper.pdf) · [Lean theorem](lean/all_prime.lean)
