# Saturation of the six central-minimum ordered diamonds

**Status:** Proved and checked in Lean 4.

This classifies the six edge orders in [Bošković–Keszegh, *Saturation of Edge-Ordered Graphs*](https://doi.org/10.37236/13742), Figure 1. In these six patterns the central edge (the edge common to both triangles) is the smallest. We do not claim a classification of orders with a different smallest edge.

For an edge-ordered host, a new copy must contain the inserted missing edge. Minimum insertion requires a witness when the edge is inserted first; every-position insertion requires a witness at each cut in the order. Saturation requires the host to avoid the pattern; semisaturation does not.

| Patterns | Minimum insertion | Every-position insertion |
|---|---|---|
| $D_0,D_1,D_2$ | Saturation and semisaturation both asymptotic to $n\log n/\log\log n$ | The same asymptotic, with leading coefficient 1 |
| $D_3,D_4,D_5$ | Saturation and semisaturation both exactly $2n-3$, for $n\ge2$ | Both linear; between $2n-3$ and $4n+\lfloor(n-4)/2\rfloor$ for $n\ge4$ |

For the first line a finite estimate is $n(k-12)$ to $n(k+2)$ for $k\ge16$, where $k$ is the least integer with $n\le k!$.

## Proof sketch

1. For the first three patterns, any minimum-insertion witness reverses the order on a pair of common neighbors. Counting agreements with a random order on high-degree vertices supplies the lower bound.
2. Refine each matrix column into successive children, assigning labels in disjoint integer intervals. The same induction builds $k!$ columns for the three opposite-order patterns. Two extra hubs supply witnesses for high insertions.
3. For the other three patterns, the need for two common neighbors of a missing edge forces at least $2n-3$ edges, unless the host is a complete bipartite graph $K_{2,n-2}$. Its hub pair cannot be witnessed if all its leaf pairs are witnessed. The known upper construction then gives equality at minimum insertion.
4. For every position, use four hubs and matched pairs of leaves. Two hubs handle low insertions, and two handle high insertions. The relative orders within a matched pair keep the initial host free of the pattern.

## Lean

The main theorem `OrderedDiamondFamily.figure1_classification` gives the finite bounds, the limiting ratios, and the exact or two-sided extremal counts in the table. It uses only `propext`, `Classical.choice`, and `Quot.sound`.

| File | Contents |
|---|---|
| [ordered_graph.lean](lean/ordered_graph.lean) | Six exact edge orders and their semisaturation conditions |
| [refined_matrix.lean](lean/refined_matrix.lean), [lift.lean](lean/lift.lean), [reversed_asymptotic.lean](lean/reversed_asymptotic.lean) | Factorial matrices, all-position constructions, and the three limiting ratios |
| [min_degree_lower.lean](lean/min_degree_lower.lean), [linear_lower.lean](lean/linear_lower.lean), [linear_upper.lean](lean/linear_upper.lean) | Lower and upper bounds giving the exact linear minimum-insertion counts |
| [linear_every.lean](lean/linear_every.lean), [main.lean](lean/main.lean) | Four-hub upper bound and the combined classification |

Build with `lake build problems.edge_ordered_diamond_family.lean.main`.

## Prior and independent work

[Bošković–Keszegh, arXiv:2408.00457v2](https://arxiv.org/abs/2408.00457v2), Corollary 19, gives the lower bound $\Omega(n\sqrt{\log n})$ for $D_0,D_1,D_2$. Their Theorems 23 and 54 give the factorial upper construction for $D_0$, and Claim 26 supplies the linear minimum-insertion upper bounds for $D_3,D_4,D_5$. The [earlier formalized $D_0$ result](../edge_ordered_diamond_d0) supplies the common opposite-order lower bound. The present result adds the matching constructions for $D_1,D_2$, the sharp minimum-insertion lower bound for $D_3,D_4,D_5$, and the linear every-position upper bound for these last three. Targeted searches by DOI, arXiv identifier, paper title, and the pattern names did not locate an earlier classification with those conclusions.

[Paper (PDF)](paper.pdf) · [LaTeX source](paper.tex)

