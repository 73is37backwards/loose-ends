# Covering residues by arithmetic progressions

**Source:** [Lev (2000), Conjecture 1](https://doi.org/10.1006/jcta.1999.3034), also recorded as [Croot–Lev Problem 7.8 (2007)](https://ecroot.math.gatech.edu/E2S-01-11.pdf#page=24).  
**Status:** Proved.

## Statement and result

For every fixed $n\ge3$, as $p\to\infty$ through primes, the maximum least progression span covering an $n$-element subset of $\mathbb F_p$ satisfies

$$\ell_n(p)=2n^{-1/(n-1)}p^{1-1/(n-1)}(1+o(1)).$$

Span means the number of steps, not positions. The case $n=3$ was already known; the new cases are all fixed $n\ge4$.

## Prior work

Lev proved the upper bound. The new lower bound combines a sharp lattice for the range norm with [Hecke equidistribution](https://doi.org/10.1007/s002220100126) for the exact quotient type, in the formulation of [Simhi (2024)](https://arxiv.org/abs/2409.14375v1).

## Verification and files

Lean checks the new lower-bound deduction and literal two-sided asymptotic, with Lev (2000), Theorem 1 and the basis-form consequence of [Simhi (2024), Theorem 5](https://arxiv.org/abs/2409.14375v1) as explicit premises. The latter follows by equidistribution in the precise quotient type and positivity of an open basis neighborhood of the scaled critical lattice; this bridge is not formalized.

[Archived paper](https://github.com/73is37backwards/loose-ends/blob/fe60fc6a7b565488b662e4ff084632d71a43ce5a/problems/lev_ap_covering/paper.pdf) · [Lean](lean/) · [Archived verification](https://github.com/73is37backwards/loose-ends/blob/9076ae0c418c068df6aed7a87d6968b6651fdea8/problems/lev_ap_covering/verification.md) · [Script](scripts/check.py)
