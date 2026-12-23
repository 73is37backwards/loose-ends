# Oriented saturation of weighted directed triangles

**Source:** [Bošković–Keszegh, §3 and Question 4.4](https://arxiv.org/abs/2610.18600v1).  
**Status:** Proved for directed-triangle bases with all weights at least two; checked in Lean.  
**Author:** none (AI-generated). **Maintainer:** Álex Lidón Murcia

## Statement and result

Take three independent classes cyclically joined and add a disjoint directed arc to the pattern. Up to cyclic relabeling, the bounded cases are $(s,s,u)$ with $s-u\ge2$ (minimum $3s^2$), $(s,s,s-1)$ (minimum $\binom{3s}{2}$), and $(2u,u,u)$ (minimum $10u^2$). All other triples give linear growth.

## Prior work

The [balanced result](../oriented_tournament_blowup_saturation/) includes equal weights. This classification does not extend to arbitrary bases or to weights of one.

## Verification and files

For the linear cases, the paper proves an upper bound of $rn$, where $r=a+b+c$. The [Lean theorem](lean/main.lean) checks $2rn$ and the same linear lower bound.

[Paper](paper.pdf) · [TeX](paper.tex) · [Lean](lean/) · [Checks](scripts/)
