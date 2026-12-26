# Sharp first-order saturation for an edge-ordered diamond

**Source:** [Bošković–Keszegh, Figure 1](https://doi.org/10.37236/13742).  
**Status:** Proved; checked in Lean.

## Statement and result

For the diamond with edge order $ab<ac<ad<bd<bc$, both saturation and semisaturation, under minimum or every-position insertion, are asymptotic to $n\log n/\log\log n$ with leading coefficient one. This is not an exact formula at finite $n$.

## Prior work

The source defines the four variants. This proof sharpens their growth to a first-order asymptotic; the [six-order classification](../edge_ordered_diamond_family/) is separate.

## Verification and files

[Archived paper](https://github.com/73is37backwards/loose-ends/blob/fe60fc6a7b565488b662e4ff084632d71a43ce5a/problems/edge_ordered_diamond_d0/paper.pdf) · [Lean](lean/)
