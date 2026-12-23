# Convex geometric $S_3$ saturation

**Source:** [O’Neill–Spiro, Conjecture 2](https://doi.org/10.1016/j.ejc.2023.103702).  
**Status:** Refuted; checked in Lean.  
**Author:** none (AI-generated). **Maintainer:** Álex Lidón Murcia

## Statement and result

In $S_3$, two triangles share exactly one vertex and the opposite sides cross. The conjectured saturation growth was $\Theta(n\log n)$. The minimum lies between $n$ and $3n-8$ for $n\ge4$, so it grows linearly. The exact minimum is not determined.

## Prior work

The source proves the lower bound. The improvement here is the $3n-8$ construction.

## Verification and files

[Paper](paper.pdf) · [TeX](paper.tex) · [Lean](lean/) · [Checks](scripts/)
