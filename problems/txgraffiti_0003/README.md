# TxGraffiti Conjecture 3

**Source:** [Caro–Davila–Pepper, Conjecture 1 (2019), p. 10](https://arxiv.org/abs/1909.09093v1); restated as [Davila–Brimkov–Pepper, Conjecture 3 (2025)](https://arxiv.org/abs/2507.17780).  
**Status:** Already known; independent later verification in Lean of an earlier counterexample family.

## Statement and result

The conjecture bounds independent domination by the size of a smallest maximal matching in every regular graph. For every $t\ge1$, a $3t$-regular example has a maximal matching of size $15t$ and independent domination number $16t$. The theorem does not classify degrees not divisible by three.

## Prior work

A [Zenodo record of August 2026](https://doi.org/10.5281/zenodo.21852504) had already given a cubic counterexample. [Afrasyab](https://arxiv.org/abs/2609.10783) proved that the same graph also has domination number 16. [Andrew Butz (5 September 2026)](https://github.com/andrewbutz22-cosmic/cubic-domination-counterexamples/blob/524630ff9e66e57e0236b6040d5aa9956500f86d/counterexample_note.tex) already gave the same uniform blow-up result for every positive multiple of three. Our base graph is isomorphic to his [R6+R6](https://github.com/andrewbutz22-cosmic/cubic-domination-counterexamples/blob/524630ff9e66e57e0236b6040d5aa9956500f86d/counterexamples.json) (see the [explicit certificate](scripts/check_butz_priority.py)). The contribution here is an independently developed Lean verification of the full blow-up family, not a new graph or degree range. Earlier Lean counterexamples at degree three are linked in the [Archived technical notes](https://github.com/73is37backwards/loose-ends/blob/9076ae0c418c068df6aed7a87d6968b6651fdea8/problems/txgraffiti_0003/NOTES.md). A [candidate report of 11 December 2026](https://evidencepress.org/releases/domination-versus-maximal-matching/) describes counterexamples also at degrees 29, 32 and every degree at least 35; we have not independently reproduced that broader result.

## Verification and files

Lean checks regularity, the matching of size $15t$ and the lower bound $16t$, which suffice for the refutation. That $16t$ is exact follows from the twin argument and the computation for $t=1$ in the notes.

[Lean](lean/) · [Checks](scripts/) · [Archived technical notes](https://github.com/73is37backwards/loose-ends/blob/9076ae0c418c068df6aed7a87d6968b6651fdea8/problems/txgraffiti_0003/NOTES.md)
