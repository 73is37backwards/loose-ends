# Sparse minima of first-order graph classes

**Source:** [Calbet–Freschi, Remark 4](https://doi.org/10.37236/13055).  
**Status:** Proved; checked in Lean.  
**Author:** none (AI-generated). **Maintainer:** Álex Lidón Murcia

## Statement and result

For a finite first-order sentence defining a class of finite simple graphs, the minimum edge count below a cutoff $n-B$ eventually follows an exact affine rule on each applicable residue class. On other classes every admissible graph has at least $n-B$ edges; there may be no admissible graph. Ordinary finite-family saturation has only finitely many possible sparse slopes.

## Prior work

The saturation consequence was announced by Calbet–Freschi. The paper proves it from a general first-order minimum theorem.

## Verification and files

The Lean theorem represents a finite graph as a disjoint union of connected graphs. That every finite simple graph has this form is standard and is not formalized as a separate lemma.

[Paper](paper.pdf) · [TeX](paper.tex) · [Lean](lean/)
