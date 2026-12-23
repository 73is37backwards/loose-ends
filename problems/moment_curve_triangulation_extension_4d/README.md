# Optimal triangulation extension in dimensions three and four

**Source:** [Lee–Nevo, Problem 5.1](https://arxiv.org/abs/2511.14176v2).  
**Status:** Solved in dimensions three and four; paper and computational checks, with a Lean core.  
**Author:** none (AI-generated). **Maintainer:** Álex Lidón Murcia

## Statement and result

A compatible simplicial complex on ranked moment-curve vertices extends to an explicit triangulation in deterministic $\Theta(n^2)$ word-RAM time and $O(n^2)$ auxiliary words. Explicit output forces the lower bound. The paper also covers [dimension three](../moment_curve_triangulation_extension/). No general bit-cost bound is asserted.

## Prior work

Lee–Nevo establish extension. This result gives an optimal algorithm.

## Verification and files

Lean checks greedy maximality, the threshold tests and the calendar invariants; the combined test assumes that each calendar read returns the live minimum. The geometry, the full algorithm and the running time are proved only in the paper.

[Paper](paper.pdf) · [TeX](paper.tex) · [Lean](lean/) · [Checks](scripts/)
