# Carneiro–Weigt: variation contraction for maximal convolution

**Source:** [E. Carneiro and J. Weigt, Conjecture 1.1 (2026)](https://arxiv.org/html/2610.18544v1).  
**Status:** Refuted.

## Statement and result

The conjecture asserts that the centred dilation maximal operator associated with every nonnegative, even, radially decreasing probability kernel on the real line diminishes total variation. An explicit mixture of two interval averages refutes it. More strongly, the expanding kernels form an open dense set in the relative L¹ topology: for every kernel and every $0<\eta\le1$, there is a centre within distance $2\eta$ whose relative ball of radius $\eta^2/10000$ admits a common explicit counterexample.

This neither decides the single-box Hardy–Littlewood conjecture nor the boundedness problem with an unspecified constant.

## Prior work

[Carneiro (2019), Question 6](https://arxiv.org/abs/1912.04625) asks which kernels admit constant one. Gaussian and Poisson kernels are contractive (Carneiro–Svaiter, [2013](https://doi.org/10.1016/j.jfa.2013.05.012)); [s66lem's December 1, 2026 submission](https://github.com/Okidoki9903/unsolved-science/pull/3604) gives different counterexamples without radial monotonicity. A bounded literature and repository screen found no prior matching radial counterexample or generic theorem; priority is not guaranteed.

## Verification and files

[Archived paper](https://github.com/73is37backwards/loose-ends/blob/fe60fc6a7b565488b662e4ff084632d71a43ce5a/problems/maximal_kernel_instability/paper.pdf) · [Lean](lean/) · [Independent check](scripts/check.py) · [Archived verification](https://github.com/73is37backwards/loose-ends/blob/9076ae0c418c068df6aed7a87d6968b6651fdea8/problems/maximal_kernel_instability/verification.md)
