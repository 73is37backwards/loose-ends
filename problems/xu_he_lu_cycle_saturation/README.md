# Bipartite even-cycle saturation (Xu–He–Lu, Conjecture 6.2)

**Source:** [Xu–He–Lu, Conjecture 6.2](https://doi.org/10.1016/j.disc.2025.114802).  
**Status:** Refuted throughout the conjectured range by a written proof, with reproducible checks; not formalized in Lean.

## Statement and result

The proposed exact saturation count for a spanning $C_{2\ell}$-free subgraph of $K_{m,n}$ is false for every $\ell\ge4$ and $m,n\ge\ell+2$. The worst-host excess above $m+n$ has linear order in $\ell$; for $m,n\ge4\ell$ the excess is of order $\log\ell$. This is not a general exact formula.

## Prior work

The proof credits the known Moon–Moser extremal graph for the two-block core. The ring paper proves the large-host logarithmic bound. [Liu (6 December 2026)](https://github.com/thriller1982/bipartite-cycle-saturation-disproof) had already refuted the conjecture for $C_8$ and $C_{10}$, checked in Lean, so the first counterexamples are not ours. The result here, of 19 December, covers every length and gives both orders of growth. [A later paper by Liu (23 December 2026)](https://github.com/thriller1982/even-cycle-saturation-uniform-linear) also proves the linear order for the worst host.

## Verification and files

The written construction uses the published maximal non-Hamiltonicity and hypohamiltonicity of odd flower snarks ([Clark–Entringer](https://doi.org/10.1007/BF02023582), [Fiorini/Goedgebeur–Zamfirescu](https://arxiv.org/abs/1608.07164)). From this folder, run `python3 scripts/verify.py`, `python3 scripts/verify_linear.py` and `python3 scripts/verify_ring.py 431` for finite checks, not a proof of the general theorem.

[Archived paper](https://github.com/73is37backwards/loose-ends/blob/fe60fc6a7b565488b662e4ff084632d71a43ce5a/problems/xu_he_lu_cycle_saturation/paper.pdf) · [Checks](scripts/) · [Ring paper (archived)](https://github.com/73is37backwards/loose-ends/blob/fe60fc6a7b565488b662e4ff084632d71a43ce5a/problems/xu_he_lu_cycle_saturation/ring.pdf)
