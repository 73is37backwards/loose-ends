# Optimal triangulation extension on the three-dimensional moment curve

**Source:** [Lee–Nevo, Problem 5.1](https://arxiv.org/abs/2511.14176v2).  
**Status:** Solved for dimension three; written proof and computational checks, with a Lean core.

## Statement and result

Given vertices in moment-curve order and a compatible simplicial complex, the algorithm produces an explicit extension to a tetrahedral triangulation in worst-case $\Theta(n^2)$ time. The bound is optimal for explicit output. The [companion result](../moment_curve_triangulation_extension_4d/) covers dimension four.

## Prior work

Lee–Nevo and Froese–Renken supply the structural basis for the persistent graph. The algorithm and its optimal bound are the contributions here.

## Verification and files

[Paper](paper.pdf) · [TeX](paper.tex) · [Lean](lean/) · [Checks](scripts/)
