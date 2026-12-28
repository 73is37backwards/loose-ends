# Páles' problem on the stability of power means

**Source:** Zs. Páles, *Problem 2 (Stability of power means)*, in: Report of Meeting, The Eighth Debrecen–Katowice Winter Seminar, [Ann. Math. Sil. 22 (2008)](https://journals.us.edu.pl/index.php/AMSIL/article/view/14054), p. 95.

**Status:** Solved. The answer is affirmative, with the constant asked for.

## Statement and result

Let $M_n(x)=\varphi^{-1}\bigl(\frac1n\sum\varphi(x_i)\bigr)$ be a quasi-arithmetic mean on the positive reals, with $\varphi$ continuous and strictly monotone. Let $x\ast y$ be the tuple of all products $x_iy_j$. If $M(x\ast y)=M(x)M(y)$ for all tuples, then $M$ is a power mean. Páles asked whether this is stable. It is:

> If $\varepsilon\le\dfrac{M_{nm}(x\ast y)}{M_n(x)M_m(y)}\le\dfrac1\varepsilon$ for all $n,m,x,y$, then there is a power mean $H_p$ with $\varepsilon\le\dfrac{H_{p,n}(x)}{M_n(x)}\le\dfrac1\varepsilon$ for all $n,x$.

In additive form: if the certainty equivalent $E(X)=\psi^{-1}(\mathbb E\psi(X))$ of a continuous, strictly increasing utility satisfies $|E(X+Y)-E(X)-E(Y)|\le\eta$ for all independent $X,Y$ with finitely many values, then there is a $p$ with $|E(X)-\frac1p\log\mathbb Ee^{pX}|\le\eta$ for all $X$ (the mean, if $p=0$).

Whether the constant $\varepsilon$ can be improved is not settled here.

## Prior work

- The exact case $\varepsilon=1$ is classical.
- Mu, Pomatto, Strack and Tamuz ([Econometrica 92 (2024)](https://doi.org/10.3982/ECTA19967)) determined all monotone functionals that are exactly additive for independent summands and take the value $c$ at each constant $c$. Their theorem concerns the exact case and is not used.
- We found no earlier answer to the problem of Páles.

## Verification and files

Lean proves both statements above, with no external premise. The remarks at the end of the archived paper are not formalized.

- [Archived paper](https://github.com/73is37backwards/loose-ends/blob/fe60fc6a7b565488b662e4ff084632d71a43ce5a/problems/pales_power_mean_stability/paper.pdf)
- [Lean: additive form](lean/Core.lean) · [Lean: means](lean/Main.lean) · [Archived verification](https://github.com/73is37backwards/loose-ends/blob/9076ae0c418c068df6aed7a87d6968b6651fdea8/problems/pales_power_mean_stability/verification.md) · [Numerical checks](scripts/check.py)
