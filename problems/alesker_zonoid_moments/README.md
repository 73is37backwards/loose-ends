# Alesker: even-moment coefficients of symmetric convex sets

**Source:** [Alesker, *Continuous rotation invariant valuations on convex sets* (1999)](https://arxiv.org/abs/math/9905204), Question 4, p. 1004.\
**Status:** Proved, for universal positivity on origin-symmetric zonoids; quadratic counterexamples for arbitrary symmetric convex sets in dimensions at least four.

## Statement and result

Alesker asks when the polynomial $\int_{\sum_i\lambda_i K_i}|x|^{2q}\,dx$ has nonnegative coefficients for centrally symmetric compact convex sets $K_i$.

For integers $d\ge1$ and $q\ge0$, universal positivity on origin-symmetric zonoids holds exactly when $d\le2$ or $q\le1$. In every other case, centered segments already give counterexamples.

For arbitrary origin-symmetric compact convex sets, positivity fails even at $q=1$ in every dimension $d\ge4$. In dimension four, one embedded octahedron and five centered segments have a fully mixed radial quadratic coefficient of $-64$. The result does not settle the arbitrary-family quadratic case in dimension three.

## Prior work

[Mao–Liu (2026)](https://arxiv.org/abs/2612.19832), Theorem 1.1 and Corollary 1.2, proved the quadratic case for zonoids; Alesker's Theorem 6.2 already covered it in the plane. The volume case is classical. The known connection between zonoids and negative-type metrics (Schneider, *Convex Bodies*, 1993, §3.5) is distinct from the quadratic-moment counterexample. No earlier equivalent results were found.

## Verification and files

[Lean](lean/main.lean) proves both results with explicit published premises: [polynomiality and continuity](https://library.slmath.org/books/Book34/files/aleskerint.pdf), Corollary 2 and Theorem 3; Mao–Liu's generic tiling and quadratic positivity; classical mixed-volume positivity; and the [weighted first variation](https://arxiv.org/abs/2402.10314v3), Proposition 4.1, in its standard zonotope facet-integral form. The actual coefficient extraction, integer witness, and dimension propagation are verified.
