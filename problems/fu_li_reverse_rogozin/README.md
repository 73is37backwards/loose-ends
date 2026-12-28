# Fu–Li: full scalar reverse Rogozin inequality

**Source:** Zhen Fu and Jiange Li, [A reverse entropy power inequality for i.i.d. log-concave random variables](https://arxiv.org/abs/2510.09206v4), Theorem 1.2 and Remark 1.3 (2026 revision).\
**Status:** Proved. Unconditional sharp solution of the arbitrary independent scalar summand question; the multidimensional extension is not claimed.

## Statement and result

Let $X_1,\ldots,X_n$ be independent real log-concave random variables with respective probability density peaks $M_i=\lVert f_i\rVert_\infty$. For independent rate-one exponentials $E_i$,

$$\lVert f_{X_1+\cdots+X_n}\rVert_\infty\geq\lVert f_{E_1/M_1+\cdots+E_n/M_n}\rVert_\infty.$$

This holds for every $n\geq1$, arbitrary positive peaks and unrelated distributions, without assuming the input densities attain their maxima. The bound is attained for every prescribed positive vector of peaks by the matched exponentials. If all $M_i=M$, the sharp bound is $M(n-1)^{n-1}e^{-(n-1)}/(n-1)!$ (factor one at $n=1$), even when the densities differ.

## Prior work

Fu and Li proved the two-input scalar theorem, leaving the comparison for more inputs and in higher dimensions open. Dispersive order, transport-majorization and the same-law signed-copy inequality are earlier ingredients. The new proof first uses matching asymmetric Laplace references, then eliminates arbitrary asymmetry via a sharp weighted split, and finally aligns all signs via a curvature property of positive exponential convolutions. This extends the earlier i.i.d. and common-mode-quantile result in this problem's development. This inequality was public in [PR #134](https://github.com/73is37backwards/loose-ends/pull/134) on 25 December 2026. On 26 December [Yoshitsugu Kojima posted a Lean proof](https://github.com/YK-math/reverse-rogozin/blob/64a9523aeeee885b67c6ae75e809cba25d7e7fe6/ReverseRogozin/Main.lean) of the same inequality and an equality characterization for two or more summands. The characterization is not proved here. See the [Archived dated priority record](https://github.com/73is37backwards/loose-ends/blob/9076ae0c418c068df6aed7a87d6968b6651fdea8/problems/fu_li_reverse_rogozin/notes/priority.md).

## Verification and files

The [archived paper](https://github.com/73is37backwards/loose-ends/blob/fe60fc6a7b565488b662e4ff084632d71a43ce5a/problems/fu_li_reverse_rogozin/paper.pdf), [Lean](lean/main.lean), [Archived proof and verification record](https://github.com/73is37backwards/loose-ends/blob/9076ae0c418c068df6aed7a87d6968b6651fdea8/problems/fu_li_reverse_rogozin/notes/verification.md) and [Archived independent review](https://github.com/73is37backwards/loose-ends/blob/9076ae0c418c068df6aed7a87d6968b6651fdea8/problems/fu_li_reverse_rogozin/notes/independent-audit.md) check the actual scalar probability laws, finite convolutions, independent random variables and min-entropy inequality, with no external unformalized mathematical premise. The [clean rebuild](scripts/check.py) and [full axiom audit](scripts/audit.lean) provide reproducibility. The multidimensional, other Rényi orders, Shannon entropy, discrete analog and extremizer uniqueness are outside this result.
