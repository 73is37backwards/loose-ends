# Convex geometric $S_3$ saturation

**Source:** [O’Neill–Spiro, Conjecture 2](https://doi.org/10.1016/j.ejc.2023.103702).  
**Status:** Refuted; checked in Lean.  
**Author:** Álex Lidón Murcia (AI-assisted)

## Statement and result

In $S_3$, two triangles share exactly one vertex and the opposite sides cross. The conjectured saturation growth was $\Theta(n\log n)$. The minimum lies between $n$ and $3n-8$ for $n\ge4$, so it grows linearly. The exact minimum is not determined.

## Prior work

The source establishes the elementary lower bound and, more strongly, $\operatorname{sat}_{\circ}(n,S_3)\ge(3/2-o(1))n$ (preprint Proposition 4.5). The new contribution here is the $3n-8$ construction; the weaker explicit lower bound $n$ is formalized alongside it.

## Verification and files

[Paper](paper.pdf) · [TeX](paper.tex) · [Lean](lean/) · [Checks](scripts/)
