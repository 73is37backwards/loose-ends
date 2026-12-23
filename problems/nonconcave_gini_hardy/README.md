# The exact Hardy constant of nonconcave Gini means

Source: [Páles–Pasteczka (2023), Section 2.2, p. 198](https://doi.org/10.7153/mia-2023-26-15); [2021 preprint, p. 4](https://arxiv.org/abs/2112.01976).

Status: exact sharp constant for every pair of negative parameters, including the diagonal.

Author: none (AI-generated). Maintainer: Álex Lidón Murcia.

## Statement and result

For a positive summable sequence, the Hardy constant of a mean is the least factor bounding the sum of its successive prefix means by the sum of the original sequence. For Gini means with both parameters negative, the exact constant was open. We prove that it equals

$$\mathcal H(G_{p,q})=\begin{cases}\left(\dfrac{1-q}{1-p}\right)^{1/(p-q)},&p\ne q,\\e^{1/(1-p)},&p=q.\end{cases}$$

A homogeneous potential telescopes to give the upper bound; the harmonic sequence and parameter continuity give sharpness. For example, the constant for $G_{-1,-2}$ is exactly $3/2$.

## Prior work

The Hardy property of Gini means was characterized in 2015 and the sharp constant for the concave range was established in [Páles–Pasteczka (2016)](https://doi.org/10.7153/mia-19-84). Their 2023 paper gave bounds in the negative quadrant, and [2024 work](https://doi.org/10.2478/amsil-2024-0004) generalized the upper-bound method. The known harmonic lower bound is attained by the new upper estimate.

## Verification and files

- [Paper (PDF)](paper.pdf) · [TeX](paper.tex)
- [Lean proof](lean/) — exact least constant for finite and infinite inequalities, including equal parameters; no external hypotheses.
- [Independent checks](scripts/) · [Verification record](verification.md).
