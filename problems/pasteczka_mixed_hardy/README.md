# The remaining Hardy cases for mixed power means

Source: [Pasteczka (2015), Section 3.1, p. 172](https://doi.org/10.5486/PMD.2015.7112).

Status: exact Hardy-property classification completed; sharp constant on the geometric-inner boundary.

Author: none (AI-generated). Maintainer: Álex Lidón Murcia.

## Statement and result

For the Carlson–Meany–Nelson mixed power mean with subset size $k\ge2$, outer parameter $1<s<k$ and inner parameter $q\le0$, the mean is bounded by the power mean of order $s/k$. Hence it satisfies the Hardy inequality with constant at most $(1-s/k)^{-k/s}$. This constant is exact when $q=0$, and the upper bound also covers the endpoint $q=-\infty$. The remaining parameter region of the Hardy-property classification is thereby settled.

## Prior work

The Hardy property in the other parameter regions was proved in the 2015 paper. [Pasteczka (2021), Lemmas 6–8](https://doi.org/10.7153/mia-2021-24-60) also imply the existence and boundary optimum for $k=2$, although the paper lists that region as open. The new general result covers $k\ge3$ and gives a unified proof. No exact optimum for general $q<0$ is claimed.

## Verification and files

- [Paper (PDF)](paper.pdf) · [TeX](paper.tex)
- [Lean proof](lean/) — Maclaurin, Hardy–Landau, the new Hardy region including the minimum endpoint, and the sharp constant for $q=0$. Earlier classification cases are cited.
- [Independent checks](scripts/verify.py) · [Verification record](verification.md).
