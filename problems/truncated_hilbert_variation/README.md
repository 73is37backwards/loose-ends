# Total variation and the truncated Hilbert transform

**Source:** R. Alaifari, L. B. Pierce, S. Steinerberger, *Lower bounds for the truncated Hilbert transform*, Rev. Mat. Iberoam. 32 (2016), 23–56 ([arXiv:1311.6845](https://arxiv.org/abs/1311.6845)), inequality (2.1).

**Status:** The conjecture is false; the obstruction to smaller powers for $1\le p\le2$ is checked in Lean.

## Statement and result

Let $I,J$ be bounded intervals, neither contained in the other, and let $H$ be the Hilbert transform. For $f$ supported on $I$ the authors proved

$$\lVert Hf\rVert_{L^2(J)}\ge c_1\exp\Bigl(-c_2\frac{\lVert f'\rVert_{L^2(I)}}{\lVert f\rVert_{L^2(I)}}\Bigr)\lVert f\rVert_{L^2(I)}$$

and conjectured that $\lVert f'\rVert_{L^2(I)}$ can be replaced by $\lVert f'\rVert_{L^1(I)}$. We prove:

- Refutation. The conjectured inequality fails for every such pair $I,J$, even for $f\in C^1_c(I)$. With $\lVert f'\rVert_{L^1(I)}$ the ratio must be squared, so Theorem 2.4 of the source is optimal.
- For $1\le p\le2$, no power smaller than $\frac{2p}{3p-2}$ can give such a lower bound.

The historical written argument gives matching lower bounds, the sharp power $1$ for $p>2$, and reconstruction sharpness when the true function has strict slack in the total-variation budget. These additional claims are not formalized.

The question (2.5) of the source, on lower bounds in terms of the norm of $f$ on $I\cap J$, is not addressed.

## Prior work

- The source proves the lower bound for $p=2$ (Theorem 2.2), states that it is sharp, and proves the lower bound for $p=1$ with the square (Theorem 2.4), and the upper bound for the rate (Corollary 2.1).
- Jaming, Pozzi and Wick ([arXiv:1605.05511](https://arxiv.org/abs/1605.05511)) repeat the conjecture and study a dyadic model. Rüland ([arXiv:1708.04285](https://arxiv.org/abs/1708.04285)) proves related estimates, with a power that is not optimal, by a method that extends to Riesz transforms. García-Ferrero and Rüland ([arXiv:2003.06402](https://arxiv.org/abs/2003.06402)) reprove the case $p=2$ for disjoint intervals without singular values; our proof of the lower bounds uses similar tools.

## Verification and files

Lean proves the refutation, and that no smaller power is possible for $1\le p\le2$, with no external premise. The lower bounds, the case $p>2$ and the consequence for reconstruction are proved only in the archived paper.

- [Archived paper](https://github.com/73is37backwards/loose-ends/blob/fe60fc6a7b565488b662e4ff084632d71a43ce5a/problems/truncated_hilbert_variation/paper.pdf)
- [Lean development](lean/Main.lean) · [Archived verification](https://github.com/73is37backwards/loose-ends/blob/9076ae0c418c068df6aed7a87d6968b6651fdea8/problems/truncated_hilbert_variation/verification.md) · [Numerical checks](scripts/check.py)
