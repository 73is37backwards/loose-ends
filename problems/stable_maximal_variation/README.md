# Stable maximal operators and total variation

**Source:** Carneiro, Finder and Sousa, [*On the variation of maximal operators of convolution type II*](https://arxiv.org/abs/1512.02715v1) (2015; published 2018), §1.2, p. 741.  
**Status:** Proved (the one-dimensional total variation question).

## Statement and result

For $1\leq\alpha\leq2$, let $P_t$ be convolution with the symmetric stable probability density of Fourier symbol $e^{-t(2\pi|\xi|)^\alpha}$. Does $P^*f=\sup_{t>0}P_t|f|$ satisfy $\mathrm{Var}(P^{\ast}f)\leq\mathrm{Var}(f)$ on the real line? Yes for every exponent in the interval: the new proof covers all $1<\alpha<2$, including bounded-variation inputs that are not integrable. The classical centred Hardy–Littlewood operator and higher-dimensional gradient estimates are not settled by this result.

## Prior work

The endpoints are the Poisson and heat maximal operators, proved by [Carneiro–Svaiter (2013)](https://doi.org/10.1016/j.jfa.2013.05.012). The 2018 paper's alternative interpolation and [González-Riquelme's fractional Poisson kernels](https://arxiv.org/abs/2105.15020) have different symbols. A compensated future-time integral supplies the missing spatial-curvature sign for the stable family.

## Verification and files

The Lean inequality assumes a family of actual continuous nonnegative unit-mass integrable kernels with the specified Fourier symbol for all positive times. Existence of this family is the classical stable-law theorem ([Nolan, Definition 1.6 and Theorem 1.9](https://edspace.american.edu/jpnolan/wp-content/uploads/sites/1720/2020/09/Chap1.pdf)); it is not formalized here.

- [Archived paper](https://github.com/73is37backwards/loose-ends/blob/fe60fc6a7b565488b662e4ff084632d71a43ce5a/problems/stable_maximal_variation/paper.pdf).
- [Lean](lean/main.lean): actual Fourier symbol, convolution, unrestricted supremum and Mathlib variation; all new exponents. The continuous stable probability density is specified by its literal standard Fourier characterization; existence of these classical laws and the already established endpoint inequalities are cited.
- [Independent checks](scripts) · [Archived verification and priority record](https://github.com/73is37backwards/loose-ends/blob/9076ae0c418c068df6aed7a87d6968b6651fdea8/problems/stable_maximal_variation/verification.md).
