# The recursive-line Zarankiewicz number on a 14-by-4 grid

**Source:** [Chen–Chen, Problem 5.1](https://arxiv.org/html/2609.11093v2#S5.SS1).\
**Status:** Proved. Exact value; both bounds checked in Lean.\
**Author:** Álex Lidón Murcia

## Statement and result

Under the strengthened recursive rectangle rule RW3+, consider selections of single cells and disjoint cell pairs on the $14\times4$ grid whose single cells contain no rectangle and are as many as possible (20). The maximum number of single cells and pairs together is 37. Combined with Chen–Chen's Theorem 1.1, the least stabilization threshold for four columns is 15 rows. The Lean exact-value theorem does not depend on that external theorem.

## Prior work

Chen–Chen left the value at $14\times4$ open and give the 15-row example used to construct the witness. [Velorin Intelligence (5 December 2026)](https://velorinintelligence.com/research/a-full-grid-is-not-a-certificate/) independently verified a 37-edge board and rejected a particular hole-free completion, but its bounded search did not settle the upper bound. [Xu and Qi (21 December 2026)](https://arxiv.org/abs/2612.34179) proved by a different route that the related maximum for sums of squares, which is at least this number, is at most 38. The result is not the ordinary Zarankiewicz number or a general sum-of-squares rank computation.

## Verification and files

[Paper](paper.pdf) · [TeX](paper.tex) · [Lean](lean/) · [Checks](scripts/) · [Reproduction guide](REPRODUCE.md) · [Audit](audit.md) · [Zenodo preprint](https://doi.org/10.5281/zenodo.25578876)
