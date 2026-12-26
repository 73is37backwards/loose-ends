# Optimal triangulation extension in dimensions three and four

**Source:** [Lee–Nevo, Problem 5.1](https://arxiv.org/abs/2511.14176v2).  
**Status:** Solved in dimensions three and four; written proof and computational checks, with a Lean core.

## Statement and result

A compatible simplicial complex on ranked moment-curve vertices extends to an explicit triangulation in deterministic $\Theta(n^2)$ word-RAM time and $O(n^2)$ auxiliary words. Explicit output forces the lower bound. The archived paper also covers [dimension three](../moment_curve_triangulation_extension/). No general bit-cost bound is asserted.

## Prior work

For both dimensions, [Lee–Nevo, Problem 5.1 and Proposition 5.2](https://arxiv.org/html/2511.14176v2#S5) already gave an $O(n^5)$ greedy algorithm and a worst-case $\Omega(n^2)$ lower bound for explicit output. The new part is the matching quadratic upper bound for vertices given in curve order.

## Verification and files

Lean checks greedy maximality, the threshold tests and the calendar invariants; the combined test assumes that each calendar read returns the live minimum. The geometry, the full algorithm and the running time are proved only in the archived paper.

[Archived paper](https://github.com/73is37backwards/loose-ends/blob/fe60fc6a7b565488b662e4ff084632d71a43ce5a/problems/moment_curve_triangulation_extension_4d/paper.pdf) · [Lean](lean/) · [Checks](scripts/)
