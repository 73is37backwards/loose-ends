# Saturation of the six central-minimum ordered diamonds

**Source:** [Bošković–Keszegh, Figure 1](https://doi.org/10.37236/13742).  
**Status:** Proved; checked in Lean.

## Statement and result

The six diamond edge orders with the shared edge first fall into two groups. For $D_0,D_1,D_2$, all four saturation and semisaturation functions are asymptotic to $n\log n/\log\log n$. For $D_3,D_4,D_5$, minimum insertion gives exactly $2n-3$ for $n\ge2$; every-position insertion grows linearly.

## Prior work

[Bošković and Keszegh](https://arxiv.org/html/2408.00457v2), Corollary 19, gave a lower bound for $D_0,D_1,D_2$. Their Claim 26 proved minimum-insertion saturation is linear for $D_3,D_4,D_5$; its construction gives the upper bound $2n-3$. Here the matching lower bound gives the exact minimum, and every-position insertion is also linear. The sharp asymptotic for $D_1,D_2$ extends the [companion result for $D_0$](../edge_ordered_diamond_d0/).

## Verification and files

[Archived paper](https://github.com/73is37backwards/loose-ends/blob/fe60fc6a7b565488b662e4ff084632d71a43ce5a/problems/edge_ordered_diamond_family/paper.pdf) · [Lean](lean/)
