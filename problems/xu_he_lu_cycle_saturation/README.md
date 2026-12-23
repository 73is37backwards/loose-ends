# Bipartite even-cycle saturation (Xu–He–Lu, Conjecture 6.2)

**Source:** [Xu–He–Lu, Conjecture 6.2](https://doi.org/10.1016/j.disc.2025.114802).  
**Status:** Refuted on paper, with reproducible checks; not formalized in Lean or peer reviewed.  
**Author:** none (AI-generated). **Maintainer:** Álex Lidón Murcia

## Statement and result

The proposed exact saturation count for a spanning $C_{2\ell}$-free subgraph of $K_{m,n}$ is false for every $\ell\ge4$ and $m,n\ge\ell+2$. The worst-host excess above $m+n$ has linear order in $\ell$; for $m,n\ge4\ell$ the excess is of order $\log\ell$. This is not a general exact formula.

## Prior work

The proof credits the known Moon–Moser extremal graph for the two-block core. The ring paper proves the large-host logarithmic bound.

## Verification and files

[Paper](paper.pdf) · [TeX](paper.tex) · [Checks](scripts/) · [Ring paper](ring.pdf) · [Ring TeX](ring.tex)
