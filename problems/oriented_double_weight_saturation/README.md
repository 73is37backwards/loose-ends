# Oriented saturation with one doubled tournament class

**Source:** [Bošković–Keszegh, Question 4.4](https://arxiv.org/abs/2610.18600v1).  
**Status:** Proved for the stated weights and prime bases; Lean plus external classification.

## Statement and result

For a prime base of order $q\ge3$, replace one class by $2u$ vertices and all others by $u\ge2$, then add a disjoint arc to the pattern. The carousel is the tournament on $q=2k+1$ points of a circle where each point beats the next $k$. For carousel bases the eventual minimum is $u^2\binom{q+2}{2}$, and in hosts with at least two isolated vertices the non-isolated part is unique up to isomorphism. All other prime bases give linear growth.

## Prior work

Bošković–Keszegh (Claim 3.8) already give bounded saturation when $u=1$ on carousels, and $q=3$ is part of the [directed-triangle classification](../oriented_weighted_triangle_saturation/). Lean checks the parent criterion and carousel result. The archived paper uses the Schmerl–Trotter classification of critical tournaments to exclude other bases.

## Verification and files

The exact carousel cost and parent criterion are formalized; parent identification and the converse use the published critical-tournament classification of [Schmerl–Trotter](https://trotter.math.gatech.edu/papers/83.pdf) in a written argument.

[Archived paper](https://github.com/73is37backwards/loose-ends/blob/fe60fc6a7b565488b662e4ff084632d71a43ce5a/problems/oriented_double_weight_saturation/paper.pdf) · [Lean](lean/) · [Checks](scripts/)
