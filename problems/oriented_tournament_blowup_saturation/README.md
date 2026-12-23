# Oriented saturation of balanced tournament blow-ups

**Source:** [Bošković–Keszegh, Question 4.4](https://arxiv.org/abs/2610.18600v1).  
**Status:** Proved for all balanced independent blow-ups; checked in Lean.  
**Author:** none (AI-generated). **Maintainer:** Álex Lidón Murcia

## Statement and result

Replace each vertex of a $q$-vertex tournament $Q$ by an independent $s$-set, with $q,s\ge2$, and add a disjoint directed arc to the pattern. The eventual saturation number is $\binom{qs+1}{2}$ for transitive $Q$, and $s^2\binom{q+1}{2}$ for nontransitive $Q$ with a twin-free completion whose vertex deletions all give $Q$. Otherwise it grows linearly.

## Prior work

The previous theorem handled [prime bases](../prime_tournament_blowup_saturation/). This does not resolve Question 4.4 for arbitrary oriented patterns or weights.

## Verification and files

[Paper](paper.pdf) · [TeX](paper.tex) · [Lean](lean/) · [Checks](scripts/)
