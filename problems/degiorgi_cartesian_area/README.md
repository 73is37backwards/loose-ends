# De Giorgi: small-data Cartesian area minimizers

**Source:** [De Giorgi (1992), Conjecture 1, p. 34](https://doi.org/10.1007/978-1-4615-3032-9_4).\
**Status:** Proved for all positive dimensions and codimensions; Lean deduction from explicit classical analytic inputs.

## Statement and result

For each $n,k\ge1$ there is $\sigma(n,k)>0$ such that, on every open ball $B\subseteq\mathbb{R}^n$ and for every bounded measurable $g:B\to\mathbb{R}^k$ with $|g|\le\sigma(n,k)$ a.e.,

$$\int_B\left(\sqrt{1+\sum_i|M_i(Du)|^2}+|u-g|\right)\,dx$$

attains its minimum among $C^1$ maps $u:B\to\mathbb{R}^k$, where the sum runs over all positive-order minors of $Du$. The threshold does not depend on the ball's radius. No boundary condition is imposed on competitors.

## Prior work

[Bellettini–Kholmatov](https://doi.org/10.1007/s11565-026-00732-2) treated one dimension and one codimension. [Continolo–Lorenzini–Scala–Scianna](https://cvgmt.sns.it/paper/7826/) established the one-dimensional case for every codimension; [Bellettini–Kholmatov–Mantegazza](https://cvgmt.sns.it/paper/8276/) and [Barchiesi–Mantegazza](https://cvgmt.sns.it/paper/8297/) established the scalar case in every dimension. The remaining case $n,k\ge2$ is settled by a uniformly convex surrogate, a radius-independent small-gradient estimate and global supporting planes of the original area integrand. [Wang](https://doi.org/10.5281/zenodo.25796282) posted another proof on 30 December 2026, twelve hours after [ours](https://github.com/73is37backwards/loose-ends/pull/157), with additional $W^{1,1}$ and $W^{2,p}$ claims. No earlier proof was found.

## Verification and files

[Lean](lean/main.lean) checks the literal conjecture and the new deductions, including the rectangular Gram–Cauchy–Binet identity, conditional only on explicitly stated classical analytic facts: [Sobolev weak compactness](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf), chain/product rules, density, integration by parts, affine changes of variables, [linear Poisson–Neumann estimates](https://doi.org/10.1137/1.9781611972030.ch2), Morrey compactness and [Gagliardo–Nirenberg interpolation](https://www.numdam.org/item/ASNSP_1959_3_13_2_115_0.pdf). These facts are not independently formalized here. No nonlinear regularity theorem or small-gradient solution is assumed. Their precise hypotheses and references are in the Lean code.
