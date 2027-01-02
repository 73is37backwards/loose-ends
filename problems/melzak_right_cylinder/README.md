# Melzak's right-cylinder problem

**Source:** [Melzak, *Problems connected with convexity* (1965), Problem 38, p. 572](https://doi.org/10.4153/CMB-1965-040-x).\
**Status:** Proved; optimal exponent $1/2$.

## Statement and result

For a compact convex body $K\subset\mathbb R^n$ with nonempty interior, a right cylinder is a set congruent to a Cartesian product of a straight segment and an $(n-1)$-dimensional convex body. Melzak asked whether a contained cylinder can always occupy a proportion at least $cn^{-a}$ of the volume for some dimension-independent $c>0$ and $a<1$.

Let $F_n$ be the infimum, over all such bodies, of the supremal contained right-cylinder volume ratio. For every $n\ge2$,

$$\frac{1}{32\sqrt n}\le F_n\le\frac{384\sqrt2}{\sqrt n}.$$

Thus a bound $cn^{-a}$ valid for all bodies and dimensions exists exactly when $a\ge1/2$. The lower bound uses isotropic normalization and a coordinate projection estimate; an anisotropically stretched regular simplex gives the upper bound. The optimal multiplicative constant is not determined here.

## Prior work

Melzak noted the bound $cn^{-1}$, from a cylinder inscribed in a cone inscribed in the body. [Macbeath (1951), pp. 59–60](https://doi.org/10.4153/CJM-1951-008-7) studied affine cone frusta. [Schymura–Wang–Xue (2025), §§2, 4](https://arxiv.org/abs/2505.07369v2) consider more general cylinders, not this right-angle constraint. No earlier matching answer was found.

## Verification and files

[Lean](lean/main.lean) checks both bounds for actual right cylinders, the extremal ratio and the exact exponent classification. It uses two explicit published premises: the isotropic inball theorem ([Kannan–Lovász–Simonovits, 1995, Theorem 4.1](https://www.renyi.hu/~miki/KannanLovSimIso.pdf#page=12)) and the standardized one-dimensional marginal density bound ([Lovász–Vempala, 2005, Theorem 5.1, Lemmas 5.2 and 5.5(a)](https://faculty.cc.gatech.edu/~vempala/papers/logcon.pdf)). The affine normalization, cylinder geometry and simplex moments are proved internally.
