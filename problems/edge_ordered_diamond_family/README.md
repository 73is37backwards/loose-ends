# Saturation of the six central-minimum ordered diamonds

**Source:** [Bošković–Keszegh, Figure 1](https://doi.org/10.37236/13742).  
**Status:** Proved; checked in Lean.

## Statement and result

The six diamond edge orders with the shared edge first fall into two groups. For $D_0,D_1,D_2$, all four saturation and semisaturation functions are asymptotic to $n\log n/\log\log n$. For $D_3,D_4,D_5$, minimum insertion gives exactly $2n-3$ for $n\ge2$; every-position insertion grows linearly.

## Prior work

The scope is limited to the six listed orders. The [companion $D_0$ proof](../edge_ordered_diamond_d0/) treats that order in detail.

## Verification and files

[Archived paper](https://github.com/73is37backwards/loose-ends/blob/fe60fc6a7b565488b662e4ff084632d71a43ce5a/problems/edge_ordered_diamond_family/paper.pdf) · [Lean](lean/)
