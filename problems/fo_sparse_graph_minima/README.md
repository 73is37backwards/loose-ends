# Sparse minima of first-order graph classes

**Source:** [Calbet–Freschi, Remark 4](https://doi.org/10.37236/13055).\
**Status:** Proved; the connected-component model is checked in Lean.

## Statement and result

For a finite first-order sentence defining a class of finite simple graphs, the minimum edge count below a cutoff $n-B$ eventually follows an exact affine rule on each applicable residue class. On other classes every admissible graph has at least $n-B$ edges; there may be no admissible graph. For saturation by a fixed finite family of graphs, only finitely many sparse slopes are possible.

## Prior work

For graph saturation, [Calbet–Freschi, Theorem 2 and Remark 3 (preprint numbering)](https://arxiv.org/pdf/2401.10847#page=3) describe sparse affine regimes and announce that finite forbidden families have only finitely many sparse slopes. The proof here gives one common period and an exact affine description below the cutoff for arbitrary first-order graph classes.

## Verification and files

The Lean theorem represents a finite graph as a disjoint union of connected graphs. That every finite simple graph has this form is standard and is not formalized as a separate lemma.

[Archived paper](https://github.com/73is37backwards/loose-ends/blob/fe60fc6a7b565488b662e4ff084632d71a43ce5a/problems/fo_sparse_graph_minima/paper.pdf) · [Lean](lean/)
