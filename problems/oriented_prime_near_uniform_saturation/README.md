# Oriented saturation of near-uniform prime tournament blow-ups

**Source:** [Bošković–Keszegh, §3 and Question 4.4](https://arxiv.org/html/2610.18600v1#S3).\
**Status:** Proved. Boundedness criterion and exact eventual costs for unequal near-uniform weights; checked in Lean.

## Statement and result

Blow up the vertices of a prime tournament $Q$ on at least three vertices into independent parts of positive sizes, then add a disjoint directed arc. Assume the smallest size $u$ and largest size $M$ satisfy $u<M<2u$.

Saturation is bounded precisely when $Q$ is vertex-transitive and exactly one part has size $u$ while all others have the same size $s$. Vertex-transitive means symmetries can move any vertex to any other; it does not mean all arcs point forward in some order. For $q$ base vertices the eventual minimum is $E=\binom{qs}{2}$ when $s=u+1$, and $E=s^2\binom q2$ otherwise. These values hold for $n\ge\max(qs,2E)$. All other profiles in range give linear growth.

## Prior work

The [balanced case](../oriented_tournament_blowup_saturation/) and [directed-triangle case](../oriented_weighted_triangle_saturation/) were already treated. Bošković–Keszegh give the bounded construction for $s=u+1$ and a general finite decision procedure. The new result is the explicit criterion and eventual costs across prime bases in this weight range. It does not cover $M\ge2u$ or the full Question 4.4.

## Verification and files

[Archived paper](https://github.com/73is37backwards/loose-ends/blob/fe60fc6a7b565488b662e4ff084632d71a43ce5a/problems/oriented_prime_near_uniform_saturation/paper.pdf) · [Lean iff](lean/bounded.lean) · [Lean exact and linear bounds](lean/main.lean) · [Independent examples](scripts/check_examples.py)
