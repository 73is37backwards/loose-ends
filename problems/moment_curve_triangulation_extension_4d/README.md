# Optimal triangulation extension in dimensions three and four

**Source:** [Lee–Nevo, Problem 5.1](https://arxiv.org/abs/2511.14176v2).  
**Status:** Solved in dimensions three and four; paper and computational checks, with a Lean core.

## Statement and result

A compatible simplicial complex on ranked moment-curve vertices extends to an explicit triangulation in deterministic $\Theta(n^2)$ word-RAM time and $O(n^2)$ auxiliary words. Explicit output forces the lower bound. The paper also covers [dimension three](../moment_curve_triangulation_extension/). No general bit-cost bound is asserted.

## Prior work

Lee–Nevo establish extension. This result gives an optimal algorithm. Lean checks the combinatorial calendar and greedy core, not the entire geometry or running-time analysis.

## Verification and files

[Paper](paper.pdf) · [TeX](paper.tex) · [Lean](lean/) · [Checks](scripts/)
