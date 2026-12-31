# Alesker: nonnegative even moments of zonoids

**Source:** [Alesker, *Continuous rotation invariant valuations on convex sets* (1999)](https://arxiv.org/abs/math/9905204), Question 4, p. 1004.\
**Status:** Proved, for universal positivity on origin-symmetric zonoids.

## Statement and result

Alesker asks when the polynomial $\int_{\sum_i\lambda_i K_i}|x|^{2q}\,dx$ has nonnegative coefficients for centrally symmetric compact convex sets $K_i$.

Fix integers $d\ge1$ and $q\ge0$. The coefficients are nonnegative for every finite family of origin-symmetric zonoids in $\mathbb R^d$ if and only if $d\le2$ or $q\le1$. In every other case, centered segments already give a counterexample. The proof uses a signed planar gap identity, a seven-segment directional fourth-moment witness, and extrusion, stretching and orthogonal products. This does not characterize arbitrary individual families of symmetric convex bodies.

## Prior work

[Mao–Liu (2026)](https://arxiv.org/abs/2612.19832), Theorem 1.1 and Corollary 1.2, proved the quadratic case asked explicitly in Question 4; the volume case is classical. Neither gives the higher-moment dichotomy. No earlier equivalent classification was found in the priority searches.

## Verification and files

[Lean](lean/main.lean) verifies the classification and counterexamples in all excluded dimensions and orders, with explicit published premises: [Alesker's polynomiality and continuity theorem](https://library.slmath.org/books/Book34/files/aleskerint.pdf) (Corollary 2, Theorem 3), Mao–Liu's generic zonotope tiling (Lemma 2.2) and quadratic positivity (Theorem 1.1 and Corollary 1.2), and classical mixed-volume positivity (Schneider, *Convex Bodies*, 1993, Theorem 5.1.6). No additional geometric propagation premise is used.
