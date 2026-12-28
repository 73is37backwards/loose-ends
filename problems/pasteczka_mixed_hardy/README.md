# The remaining Hardy cases for mixed power means

**Source:** [Pasteczka (2015), Section 3.1, p. 172](https://doi.org/10.5486/PMD.2015.7112).\
**Status:** Proved. Exact Hardy-property classification completed; sharp constant on the geometric-inner boundary.

## Statement and result

For inputs shorter than $k$, use the inner power mean. For the Carlson–Meany–Nelson mixed power mean with subset size $k\ge2$, outer parameter $1<s<k$ and inner parameter $q\le0$, the mean is bounded by the power mean of order $s/k$. Hence it satisfies the Hardy inequality with constant at most $(1-s/k)^{-k/s}$. This constant is exact when $q=0$, and the upper bound also covers the endpoint $q=-\infty$. The remaining parameter region of the Hardy-property classification is thereby settled.

## Prior work

The Hardy property in the other parameter regions was proved in the 2015 paper. [Pasteczka (2021), Lemmas 6–8](https://doi.org/10.7153/mia-2021-24-60) also imply the existence and boundary optimum for $k=2$, although that paper lists the region as open. The new general result covers $k\ge3$ and gives a unified proof. No exact optimum for general $q<0$ is claimed.

## Verification and files

- [Archived paper](https://github.com/73is37backwards/loose-ends/blob/fe60fc6a7b565488b662e4ff084632d71a43ce5a/problems/pasteczka_mixed_hardy/paper.pdf)
- [Lean proof](lean/) — Maclaurin, Hardy–Landau, the new Hardy region including the minimum endpoint, and the sharp constant for $q=0$. Earlier classification cases are cited.
- [Independent checks](scripts/verify.py) · [Archived verification record](https://github.com/73is37backwards/loose-ends/blob/9076ae0c418c068df6aed7a87d6968b6651fdea8/problems/pasteczka_mixed_hardy/verification.md).
