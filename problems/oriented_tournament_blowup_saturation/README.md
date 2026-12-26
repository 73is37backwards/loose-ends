# Oriented saturation of balanced tournament blow-ups

**Source:** [Bošković–Keszegh, Question 4.4](https://arxiv.org/abs/2610.18600v1).  
**Status:** Proved for all balanced independent blow-ups; checked in Lean.

## Statement and result

Replace each vertex of a $q$-vertex tournament $Q$ by an independent $s$-set, with $q,s\ge2$, and add a disjoint directed arc to the pattern. The eventual saturation number is $\binom{qs+1}{2}$ for transitive $Q$, and $s^2\binom{q+1}{2}$ for nontransitive $Q$ when some tournament on $q+1$ vertices has no twins and becomes $Q$ whenever one vertex is deleted. Two vertices are twins if every other vertex is joined to both in the same direction. Otherwise it grows linearly.

## Prior work

Bošković–Keszegh settled the case $s=1$ (Lemma 3.2) and proved boundedness for transitive $Q$ (Theorem 1.9). Our earlier theorem handled [prime bases](../prime_tournament_blowup_saturation/). This does not resolve Question 4.4 for arbitrary oriented patterns or weights.

## Verification and files

[Archived paper](https://github.com/73is37backwards/loose-ends/blob/fe60fc6a7b565488b662e4ff084632d71a43ce5a/problems/oriented_tournament_blowup_saturation/paper.pdf) · [Lean](lean/) · [Checks](scripts/)
