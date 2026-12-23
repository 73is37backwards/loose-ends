# Rivera's conjecture on kth roots of permutations

**Source:** [Rivera, Conjecture 1.4](https://arxiv.org/abs/2611.38356v1).  
**Status:** Proved for positive $k$; checked in Lean.  
**Author:** Álex Lidón Murcia (AI-assisted)

## Statement and result

Let $T_k(c)$ be the sum of the signs of permutations of $c$ elements whose $k$th power is the identity. If $T_k(c)=0$ and $c\ge2$, then $c(c-1)$ divides $k$, including the even-$k$ case Rivera conjectured. The paper gives a prime-by-prime valuation formula.

## Prior work

Rivera proved the radical divisibility; [version 2](https://arxiv.org/abs/2611.38356v2) of the source records the resolution. [A. Curtis](https://doi.org/10.5281/zenodo.24645165) independently obtained the valuation; this proof avoids Dwork's lemma and is checked in Lean. Rivera also acknowledges a proof independently communicated by Noah Puckett. [TrureTuring](https://github.com/the-omega-institute/trureturing/pull/38224) subsequently published a formal proof of the even-$k$ conjecture on 2 December 2026.

## Verification and files

[Paper](paper.pdf) · [TeX](paper.tex) · [Lean](lean/) · [Checks](scripts/) · [Verification](verification.md)
