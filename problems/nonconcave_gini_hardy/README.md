# The exact Hardy constant of nonconcave Gini means

**Source:** [Páles–Pasteczka (2023), Section 2.2, p. 198](https://doi.org/10.7153/mia-2023-26-15); [2021 preprint, p. 4](https://arxiv.org/abs/2112.01976).  
**Status:** Independently derived and formally verified exact sharp constant for every pair of negative parameters, including the diagonal. The formula is an implicit consequence of earlier work.

## Statement and result

For a positive summable sequence, the Hardy constant of a mean is the least factor bounding the sum of its successive prefix means by the sum of the original sequence. For Gini means with both parameters negative, the 2023 paper explicitly left the exact value open. We independently prove that, for $p\ne q$, it equals

$$\mathcal H(G_{p,q})=\left(\frac{1-q}{1-p}\right)^{1/(p-q)},$$

and that $\mathcal H(G_{p,p})=e^{1/(1-p)}$.

A homogeneous potential telescopes to give the upper bound; the harmonic sequence and parameter continuity give sharpness. For example, the constant for $G_{-1,-2}$ is exactly $3/2$.

## Prior work

The Hardy property of Gini means was characterized in 2015 and the sharp constant for the concave range was established in [Páles–Pasteczka (2016)](https://doi.org/10.7153/mia-19-84). Their 2023 paper gave bounds in the negative quadrant, and [2024 work](https://doi.org/10.2478/amsil-2024-0004) generalized the upper-bound method. A sharper reading of [Pasteczka (2022), Proposition 4.4 and proof of Theorem 4.5](https://doi.org/10.7153/mia-2022-25-65) gives the same exact bound by Jensen, although the author stated a weaker estimate. The known harmonic lower bound is attained. The contribution here is an independent potential proof and complete formal verification, not priority of the formula.

## Verification and files

- [Archived paper](https://github.com/73is37backwards/loose-ends/blob/fe60fc6a7b565488b662e4ff084632d71a43ce5a/problems/nonconcave_gini_hardy/paper.pdf)
- [Lean proof](lean/) — exact least constant for finite and infinite inequalities, including equal parameters; no external hypotheses.
- [Independent checks](scripts/) · [Verification record](verification.md).
