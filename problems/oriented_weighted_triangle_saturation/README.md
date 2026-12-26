# Oriented saturation of weighted directed triangles

**Source:** [Bošković–Keszegh, §3 and Question 4.4](https://arxiv.org/abs/2610.18600v1).  
**Status:** Proved for directed-triangle bases with all weights at least two; checked in Lean.

## Statement and result

Take three independent classes cyclically joined and add a disjoint directed arc to the pattern. Up to cyclic relabeling, the bounded cases are $(s,s,u)$ with $s-u\ge2$ (minimum $3s^2$), $(s,s,s-1)$ (minimum $\binom{3s}{2}$), and $(2u,u,u)$ (minimum $10u^2$). All other triples give linear growth.

## Prior work

For patterns with an isolated arc, [Bošković–Keszegh, Lemma 1.5 and Corollary 3.4](https://arxiv.org/html/2610.18600v1#S3.SS1) already gave a bounded/linear dichotomy and a finite test for each fixed input. Here the weight triples are classified by formulas, including the exact eventual constants. The [balanced result](../oriented_tournament_blowup_saturation/) includes equal weights. This classification does not extend to arbitrary bases or to weights of one.

## Verification and files

For the linear cases, the archived paper proves an upper bound of $rn$, where $r=a+b+c$. The [Lean theorem](lean/main.lean) checks $2rn$ and the same linear lower bound.

[Archived paper](https://github.com/73is37backwards/loose-ends/blob/fe60fc6a7b565488b662e4ff084632d71a43ce5a/problems/oriented_weighted_triangle_saturation/paper.pdf) · [Lean](lean/) · [Checks](scripts/)
