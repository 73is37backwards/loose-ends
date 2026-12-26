# Damásdi–Frankl–Pach–Pálvölgyi Conjecture 4.1: nearly-Ramsey triangles

**Source:** [Damásdi–Frankl–Pach–Pálvölgyi, Conjecture 4.1 (EUROCOMB 2023, p. 324)](https://doi.org/10.5817/CZ.MUNI.EUROCOMB23-044); [expanded version](https://arxiv.org/html/2504.10687v2#S4).\
**Status:** Proved; checked in Lean.

## Statement and result

A triangle is nearly-Ramsey if every two-colouring of the circle contains arbitrarily close monochromatic copies. For a circle of circumference one, the nearly-Ramsey triangles are exactly those with a diameter as a side and four isolated shapes with gap ratios $(1,2,4)$, $(1,2,5)$, $(1,2,9)$ or $(2,3,7)$.

## Prior work

Earlier work supplies sufficiency, proposes alternating colourings for the converse, and uses integer multiplication for exact avoidance. Averkov, Krümpelmann and Weltge ([2015, Theorem 4](https://arxiv.org/abs/1509.05200)) classified the maximal lattice-free polygons with half-integral vertices, a closely related finite list; whether the necessity below can be read off from it has not been written out. The contribution here is the strict multiplier theorem giving necessity in the robust chord-distance model.

## Verification and files

[Archived paper](https://github.com/73is37backwards/loose-ends/blob/fe60fc6a7b565488b662e4ff084632d71a43ce5a/problems/dfpp_nearly_ramsey_triangles/paper.pdf) · [Lean](lean/) · [Checks](scripts/)
