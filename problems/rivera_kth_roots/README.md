# Rivera's conjecture on kth roots of permutations

**Source:** [Rivera, Conjecture 1.4](https://arxiv.org/abs/2611.38356v1).\
**Status:** Already known; independent proof for positive $k$, checked in Lean.\
**Author:** Álex Lidón Murcia

## Statement and result

Let $T_k(c)$ be the sum of the signs of permutations of $c$ elements whose $k$-th power is the identity. If $T_k(c)=0$ and $c\ge2$, then $c(c-1)$ divides $k$, as Rivera conjectured for even $k$; for odd $k$ the count is never zero. For a prime $p$ with $c\equiv0$ or $1\pmod{p^{v_p(k)+1}}$, where $v_p$ is the $p$-adic valuation, the paper gives a formula for the exact power of $p$ dividing $T_k(c)$.

## Prior work

The formula is a special case of [Krattenthaler and Müller (2015), Corollary 4](https://arxiv.org/abs/1412.7014), so the conjecture follows from their work; the paper spells out the deduction. Rivera proved the radical divisibility; [version 2](https://arxiv.org/abs/2611.38356v2) of the source records the resolution. [A. Curtis](https://doi.org/10.5281/zenodo.24645165) proved the conjecture and the valuation formula independently, earlier on the same day (1 December 2026); the proof here avoids Dwork's lemma. [Ximing Wang](https://github.com/vexpaer/justsomepaper/tree/4535d9f5b92a65660dd3d20619990f66a45951ef/formalizations/rivera-kth-roots-parity) published a Lean proof that same day, also before ours, and pointed out the link with Krattenthaler and Müller. For $k$ a power of an odd prime the formula goes back to [Katsurada, Takegahara and Yoshida (2000)](https://doi.org/10.1080/00927870008826958). Rivera also acknowledges a proof independently communicated by Noah Puckett. A [formal proof of the conjecture for even k](https://github.com/the-omega-institute/trureturing/pull/38224) appeared in the TrureTuring repository on 2 December 2026.

## Verification and files

[Paper](paper.pdf) · [TeX](paper.tex) · [Lean](lean/) · [Checks](scripts/) · [Verification](verification.md)
