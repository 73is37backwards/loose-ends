# Oriented saturation of balanced blow-ups of prime tournaments

**Source:** [Bošković–Keszegh, Question 4.4](https://arxiv.org/abs/2610.18600v1).  
**Status:** Proved for balanced prime bases; checked in Lean.  
**Author:** none (AI-generated). **Maintainer:** Álex Lidón Murcia

## Statement and result

For the independent $s$-fold blow-up of a prime tournament $Q$ on $q$ vertices, plus a disjoint directed arc, the eventual minimum is $s^2\binom{q+1}{2}$ if a tournament on $q+1$ vertices has every deletion isomorphic to $Q$. Otherwise the minimum grows linearly. Here $q\ge3$ and $s\ge2$.

## Prior work

The [general balanced result](../oriented_tournament_blowup_saturation/) later extends the classification to all tournament bases.

## Verification and files

[Paper](paper.pdf) · [TeX](paper.tex) · [Lean](lean/) · [Checks](scripts/)
