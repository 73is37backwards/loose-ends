# Outer-volume-ratio comparison for unconditional bodies

**Source:** [Koldobsky–Paouris–Zvavitch, arXiv:1912.00880v1](https://arxiv.org/abs/1912.00880v1), p. 2 (2019); [published version](https://doi.org/10.1512/iumj.2022.71.8838).\
**Status:** Refuted; even with unconditional bodies and density, no absolute multiplier of outer volume ratio suffices.

## Statement and result

For origin-symmetric convex bodies $K,L$ and one measure $\mu$ with continuous nonnegative even density, suppose $\mu(K\cap H)\le\mu(L\cap H)$ for every central hyperplane $H$. The source asks whether this implies $\mu(K)\le d_{\mathrm{ovr}}(K,\mathcal I_n)\mu(L)$, where $\mathcal I_n$ is the class of intersection bodies.

For every $m\ge1$, put $n=400m^2$, $K=[-1,1]^n$ and $L=3B_2^n$. There is a common continuous nonnegative unconditional density satisfying the section inequalities, with $0<\mu(L)<\infty$, $d_{\mathrm{ovr}}(K,\mathcal I_n)\le3$ and

$$\frac{\mu(K)}{\mu(L)}\ge\frac{(3/4)^{40}}{80}\sqrt n.$$

The construction separates the high density on the cube outside the radius-three ball from normalized tapered bumps near the points $\pm2e_i$ in the ball outside the cube; at least half the coordinate axes have small projection on any unit normal. Thus even an arbitrary absolute multiple of the proposed factor cannot suffice.

## Prior work

[Giannopoulos–Koldobsky–Zvavitch (2023), §4.1, (4.3)](https://arxiv.org/abs/2302.04347) restate the question. [Koldobsky–Zvavitch (2026), Theorem 1.2 and §4](https://arxiv.org/abs/2608.02098) establish sharp unrestricted order and use support-separated gluing; their result does not give bounded outer volume ratio or fixed unconditional cube/ball examples. [Koldobsky–Paouris–Zymonopoulou (2011), Proposition 6.1](https://arxiv.org/abs/1105.2629v1) show that the cube is at Banach–Mazur distance at least $c\sqrt n$ from $\mathcal I_n$, a statement about distances that does not mention measures. No earlier equivalent was found in the searches on 1 January 2027.

## Verification and files

[Lean](lean/main.lean) checks both bodies, the continuous sign-invariant common density, all Euclidean central sections, the mass ratio and a containing ball with an explicit intersection-body witness and volume bound. The sole external premise is the weaker form $|[-1,1]^n\cap H|\le2^n$ of [Ball's cube-section bound (1986), pp. 465–473](https://doi.org/10.1090/S0002-9939-1986-0840631-0). The density is nonnegative; strict positivity is not claimed.
