# Optimal triangulation extension on the three-dimensional moment curve

**Source:** [Lee–Nevo, Problem 5.1](https://arxiv.org/abs/2511.14176v2).  
**Status:** Solved for dimension three; written proof and computational checks, with a Lean core.

## Statement and result

Given vertices in moment-curve order and a compatible simplicial complex, the algorithm produces an explicit extension to a tetrahedral triangulation in worst-case $\Theta(n^2)$ time. The bound is optimal for explicit output. The [companion result](../moment_curve_triangulation_extension_4d/) covers dimension four.

## Prior work

[Lee–Nevo, §5](https://arxiv.org/html/2511.14176v2#S5) gave an $O(n^5)$ algorithm and a quadratic worst-case lower bound for explicit output. [Froese–Renken](https://arxiv.org/abs/1911.05012) give the persistent-graph characterization. The contribution here is a matching quadratic-time construction.

## Verification and files

Lean checks the ordered-graph core: the allowed graph's property, its greatest persistent subgraph and the row sweep. The geometry, the Froese–Renken correspondence, the reconstruction and the running time are proved only in the archived paper.

[Archived paper](https://github.com/73is37backwards/loose-ends/blob/fe60fc6a7b565488b662e4ff084632d71a43ce5a/problems/moment_curve_triangulation_extension/paper.pdf) · [Lean](lean/) · [Checks](scripts/)
