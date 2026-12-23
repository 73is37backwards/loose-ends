# TxGraffiti Conjecture 3

**Source:** [Caro–Davila–Pepper, Conjecture 1 (2019), p. 10](https://arxiv.org/abs/1909.09093v1); restated as [Davila–Brimkov–Pepper, Conjecture 3 (2025)](https://arxiv.org/abs/2507.17780).  
**Status:** Previously refuted in degree three; extension to every positive multiple of three checked in Lean.  
**Author:** none (AI-generated). **Maintainer:** Álex Lidón Murcia

## Statement and result

The conjecture bounds independent domination by the size of a smallest maximal matching in every regular graph. For every $t\ge1$, a $3t$-regular example has a maximal matching of size $15t$ and independent domination number $16t$. The theorem does not classify degrees not divisible by three.

## Prior work

A [Zenodo record of August 2026](https://doi.org/10.5281/zenodo.21852504) had already given a cubic counterexample. [Afrasyab](https://arxiv.org/abs/2609.10783) proved that the same graph also has domination number 16. The construction here extends the failure to every positive multiple of three and gives a cubic example distinct from the graph studied by Afrasyab (the new graph has a bridge). It does not claim the first refutation.

## Verification and files

Lean checks regularity, the matching of size $15t$ and the lower bound $16t$, which suffice for the refutation. That $16t$ is exact follows from the twin argument and the computation for $t=1$ in the notes.

[Lean](lean/) · [Checks](scripts/) · [Technical notes](NOTES.md)
