# Fu–Li: full scalar reverse Rogozin inequality

Source: Zhen Fu and Jiange Li, [A reverse entropy power inequality for i.i.d. log-concave random variables](https://arxiv.org/abs/2510.09206v4), Theorem 1.2 and Remark 1.3 (2026 revision).

Status: Unconditional sharp solution of the arbitrary independent scalar summand question; the multidimensional extension is not claimed.

## Statement and result

Let $X_1,\ldots,X_n$ be independent real log-concave random variables with respective probability density peaks $M_i=\|f_i\|_\infty$. For independent rate-one exponentials $E_i$,
$$\left\|f_{X_1+\cdots+X_n}\right\|_\infty
\geq \left\|f_{E_1/M_1+\cdots+E_n/M_n}\right\|_\infty.$$
This holds for every $n\geq1$, arbitrary positive peaks and unrelated distributions, without assuming the input densities attain their maxima. The bound is attained for every prescribed positive vector of peaks by the matched exponentials. If all $M_i=M$, the sharp bound is $M(n-1)^{n-1}e^{-(n-1)}/(n-1)!$ (factor one at $n=1$), even when the densities differ.

## Prior work

Fu and Li proved the two-input scalar theorem, leaving the comparison for more inputs and in higher dimensions open. Dispersive order, transport-majorization and the same-law signed-copy inequality are earlier ingredients. The new proof first uses matching asymmetric Laplace references, then eliminates arbitrary asymmetry via a sharp weighted split, and finally aligns all signs via a curvature property of positive exponential convolutions. This extends the earlier i.i.d. and common-mode-quantile result in this problem's development. A [final bounded priority search](notes/priority.md) found no equivalent finite arbitrary-independent scalar theorem; absolute novelty is not asserted.

## Verification and files

The [archived paper](https://github.com/73is37backwards/loose-ends/blob/fe60fc6a7b565488b662e4ff084632d71a43ce5a/problems/fu_li_reverse_rogozin/paper.pdf), [Lean](lean/main.lean), [proof and verification record](notes/verification.md) and [independent review](notes/independent-audit.md) check the actual scalar probability laws, finite convolutions, independent random variables and min-entropy inequality, with no external unformalized mathematical premise. The [clean rebuild](scripts/check.py) and [full axiom audit](scripts/audit.lean) provide reproducibility. The multidimensional, other Rényi orders, Shannon entropy, discrete analog and extremizer uniqueness are outside this result. No human mathematical review is asserted.
