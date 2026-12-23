# Oriented saturation with one doubled tournament class

**Source:** [Bošković–Keszegh, Question 4.4](https://arxiv.org/abs/2610.18600v1).  
**Status:** Proved for the stated weights and prime bases; Lean plus external classification.  
**Author:** none (AI-generated). **Maintainer:** Álex Lidón Murcia

## Statement and result

For a prime base of order $q\ge3$, replace one class by $2u$ vertices and all others by $u\ge2$, then add a disjoint arc to the pattern. For carousel bases the eventual minimum is $u^2\binom{q+2}{2}$ and the active part is unique for hosts with at least two isolated vertices. All other prime bases give linear growth.

## Prior work

Lean checks the parent criterion and carousel result. The paper uses the Schmerl–Trotter classification of critical tournaments to exclude other bases.

## Verification and files

[Paper](paper.pdf) · [TeX](paper.tex) · [Lean](lean/) · [Checks](scripts/)
