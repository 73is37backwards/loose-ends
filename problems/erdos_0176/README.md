# Erdős #176: discrepancy of k-term progressions

**Source:** [Erdős Problems #176](https://www.erdosproblems.com/176).  
**Status:** Partial result here; stronger discrepancy-two bounds and a negative proportional-threshold answer have been reported externally.

## Statement and result

Let $N(k,\ell)$ be the least interval length needed to force a $k$-term progression of discrepancy at least $\ell$ in every two-colouring. For fixed $0<c<1$, the [Archived gram argument](https://github.com/73is37backwards/loose-ends/blob/9076ae0c418c068df6aed7a87d6968b6651fdea8/problems/erdos_0176/gram_carry_rank.md) gives $N(k,c\sqrt{k})=O_c(k^2)$ with the threshold rounded as in the note. For odd primes $p$, the Gram upper bound and the [earlier lower bound of Goss](https://doi.org/10.5281/zenodo.21430486) give $p^2-p+2\le N(p,2)\le2p^2+2p-4$.

## Prior work

The [Davis collection](https://itsdavis.com/solved-conjectures/results/erdos-176-proportional/paired-scales/) disproves a fixed exponential upper bound at proportional thresholds. The Gram note supersedes this repository's older paper bounds. [Perez-Valseca (21 December 2026)](https://github.com/alejandroperezvalseca/erdos-176) reports $N(k,2)\le k^2$ with finite computer-assisted checks, and explicitly credits our Gram argument as an antecedent of the general bounds. See the [Archived technical notes](https://github.com/73is37backwards/loose-ends/blob/9076ae0c418c068df6aed7a87d6968b6651fdea8/problems/erdos_0176/NOTES.md#prior-and-independent-work) for precise scope and verification.

## Verification and files

The Gram proof is written, not formalized in Lean. The independent checks are `python3 scripts/gram_carry_rank.py` and `python3 scripts/small_values.py` from this folder. The even-length formula was established by Spencer (1973), as recorded by [Erdős–Graham (1979), p. 331](https://www.renyi.hu/~p_erdos/1979-07.pdf#page=7).

[Archived paper](https://github.com/73is37backwards/loose-ends/blob/fe60fc6a7b565488b662e4ff084632d71a43ce5a/problems/erdos_0176/paper.pdf) · [Checks](scripts/) · [Archived technical notes](https://github.com/73is37backwards/loose-ends/blob/9076ae0c418c068df6aed7a87d6968b6651fdea8/problems/erdos_0176/NOTES.md)
