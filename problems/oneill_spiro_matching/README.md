# O’Neill–Spiro Conjecture 1: the unique minimum for a convex geometric matching

**Source:** [O’Neill–Spiro, Conjecture 1](https://doi.org/10.1016/j.ejc.2023.103702).  
**Status:** Proved, including uniqueness; checked in Lean.  
**Author:** none (AI-generated). **Maintainer:** Álex Lidón Murcia

## Statement and result

A family of $r$-edges on a convex polygon is saturated if it contains no geometrically disjoint pair but adding any missing $r$-edge creates one. For $r\ge3$ and $n\ge2r^5$, the proposed family is the unique smallest one up to rotation. The paper gives the exact size; the threshold is not claimed optimal.

## Prior work

The source gives the construction, characterizes saturated families, and already proves optimality and uniqueness for $r=3$ (Theorem 1.1). The new result establishes eventual optimality and uniqueness for every $r\ge4$.

## Verification and files

[Paper](paper.pdf) · [TeX](paper.tex) · [Lean](lean/)
