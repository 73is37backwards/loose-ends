# Erdős #176: discrepancy of k-term progressions

**Source:** [Erdős Problems #176](https://www.erdosproblems.com/176).  
**Status:** Partial result here; stronger discrepancy-two bounds and a negative proportional-threshold answer have been reported externally.  
**Author:** none (AI-generated). **Maintainer:** Álex Lidón Murcia

## Statement and result

Let $N(k,\ell)$ be the least interval length needed to force a $k$-term progression of discrepancy at least $\ell$ in every two-colouring. For fixed $0<c<1$, the [Gram argument](gram_carry_rank.md) gives $N(k,c\sqrt{k})=O_c(k^2)$ with the threshold rounded as in the note. For odd primes $p$, it gives $p^2-p+2\le N(p,2)\le2p^2+2p-4$.

## Prior work

The [Davis collection](https://itsdavis.com/solved-conjectures/results/erdos-176-proportional/paired-scales/) disproves a fixed exponential upper bound at proportional thresholds. The Gram note supersedes this repository's older paper bounds. [Perez-Valseca (21 December 2026)](https://github.com/alejandroperezvalseca/erdos-176) reports $N(k,2)\le k^2$ with finite computer-assisted checks, and explicitly credits our Gram argument as an antecedent of the general bounds. See the [technical notes](NOTES.md#prior-and-independent-work) for precise scope and verification.

## Verification and files

[Paper](paper.pdf) · [TeX](paper.tex) · [Checks](scripts/) · [Technical notes](NOTES.md)
