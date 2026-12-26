# Damásdi–Frankl–Pach–Pálvölgyi Conjecture 4.1: nearly-Ramsey triangles

**Source:** [Damásdi–Frankl–Pach–Pálvölgyi, Conjecture 4.1 (EUROCOMB 2023, p. 324)](https://doi.org/10.5817/CZ.MUNI.EUROCOMB23-044); [expanded version](https://arxiv.org/html/2504.10687v2#S4).\
**Status:** Proved; checked in Lean.

## Statement and result

A triangle is nearly-Ramsey if every two-colouring of the circle contains arbitrarily close monochromatic copies. For a circle of circumference one, the nearly-Ramsey triangles are exactly those with a diameter as a side and four isolated shapes with gap ratios $(1,2,4)$, $(1,2,5)$, $(1,2,9)$ or $(2,3,7)$.

## Prior work

Damásdi–Frankl–Pach–Pálvölgyi proved sufficiency and proposed alternating colourings for the converse. For rational gaps, the strict multiplier exceptions also follow from [Averkov–Krümpelmann–Weltge, Theorem 4](https://arxiv.org/pdf/1509.05200#page=10) after a change of lattice and a finite check: outside the diameter case, a triple with no strict multiplier has reduced denominator at most 18. Their theorem classifies lattice-free polygons, not nearly-Ramsey triangles. The proof here treats all gap triples and gives an avoiding colouring with a positive margin for each excluded shape.

## Verification and files

[Archived paper](https://github.com/73is37backwards/loose-ends/blob/fe60fc6a7b565488b662e4ff084632d71a43ce5a/problems/dfpp_nearly_ramsey_triangles/paper.pdf) · [Lean](lean/) · [Checks](scripts/)
