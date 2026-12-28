# The sharp constant in Hardy's inequality on a finite interval

**Source:** I. Gadjev, *Bounds and almost extremisers for the finite-interval Hardy inequality for all p > 1*, [arXiv:2612.10593v3](https://arxiv.org/abs/2612.10593v3) (14 December 2026), Remark 4.3. The value of the limit was conjectured by J. J. Bolmarcich, *J. Math. Anal. Appl.* 56 (1976), 84–101 ([doi](https://doi.org/10.1016/0022-247X(76)90009-3)), p. 87, for a class of kernels that contains Hardy's.\
**Status:** Proved for Hardy's kernel, with power weights: the limit exists and has the conjectured value. It follows from an exact formula for the sharp constant. For other kernels see [homogeneous_finite_sections](../homogeneous_finite_sections).

## Statement and result

Let $p>1$, $q=p/(p-1)$, $0<a<b<\infty$, and let $d(a,b)$ be the best constant in

$$\int_a^b\Bigl(\frac1x\int_a^xf\Bigr)^p dx\le d(a,b)\int_a^bf^p dx,\qquad f\ge0.$$

Bolmarcich proved that $q^p-d(a,b)$ has order $\ln^{-2}(b/a)$ for long intervals and conjectured the coefficient. Gadjev, for $1<p<2$, asked for the expansion $q^p\bigl(1-A(p)\ln^{-2}(b/a)+o(\ln^{-2}(b/a))\bigr)$ with an explicit $A(p)$. We prove, for all $p>1$:

- Exact formula. $d(a,b)=1/\mu$, where $\mu>q^{-p}$ is the unique solution of $\int_0^\infty\frac{ds}{\mu-(p-1)s+(p-1)s^q}=\ln\frac ba$. Equality with a finite right side holds exactly for the nonnegative multiples of one explicit function, up to equality almost everywhere.
- Asymptotics. $\ln^2(b/a)\bigl(q^p-d(a,b)\bigr)\to2\pi^2q^{p+1}$ as $b/a\to\infty$, that is, $A(p)=2\pi^2q$.

Both hold with a power weight $x^\theta$ on both sides, the first for all real $\theta$ and the second for $\theta<p-1$ with the corresponding constants.

## Prior work

- For $p=2$ the exact constant is due to [Dimitrov–Gadjev–Ismail](https://arxiv.org/abs/2306.08172), and with power weights to [Gesztesy–Pang](https://arxiv.org/abs/2408.01884). For $p\ne2$ Bolmarcich proved the right order in 1976, and Gadjev recently proved two-sided bounds of this order ([p ≥ 2](https://doi.org/10.1007/s10476-026-00151-7), [weights](https://arxiv.org/abs/2606.09067), [all p](https://arxiv.org/abs/2612.10593v3)).
- For the finite discrete inequality the analogous limit was proved by [Ackermans (1964), p. 78, formula (1)](https://doi.org/10.6100/IR9599) (see also [arXiv:2612.13332](https://arxiv.org/abs/2612.13332v3)); see also [Gao](https://arxiv.org/abs/0712.1777). [Huang](https://arxiv.org/abs/2609.10598v2) gave a full expansion. These papers do not cover the continuous case.
- For general weights, [Boyd (1969)](https://doi.org/10.2140/pjm.1969.30.367) showed that the best constant is attained and that the extremal functions are given by a boundary value problem; see also Beesack (1961) and Tomaselli (1969). [Howard–Schep (1990), Theorem 1](https://people.math.sc.edu/howard/Reprints/lpnorms.pdf#page=2) already gives the critical weight $\theta=p-1$: with $t=\log(x/a)$ this is precisely the Volterra norm on an interval of length $\log(b/a)$. [Ferone–Nitsch–Trombetti (2012), proof of Lemma 2.2, equation (2.4)](https://arxiv.org/pdf/1207.0680#page=5) derives the same autonomous equation and separates variables for the related Neumann–Neumann eigenvalue problem; the Hardy problem uses a zero value at one end and a zero derivative at the other. Neither reference states the general Hardy long-interval coefficient above.
- [Gadjev's v1 (7 December 2026)](https://arxiv.org/abs/2612.10593v1) claimed the normalized coefficient $\pi^2p^3/(2(p-1)^2)$, which differs from $2\pi^2p/(p-1)$ except at $p=2$. [Version 2 (9 December)](https://arxiv.org/abs/2612.10593v2) dropped that coefficient; [v3 (14 December)](https://arxiv.org/abs/2612.10593v3) asks for the coefficient for $1<p<2$.

## Verification and files

Lean proves the exact formula, existence and uniqueness of $\mu$, that equality with a finite right side holds, among measurable $f\ge0$, exactly for the nonnegative multiples, almost everywhere, of one positive function, and the limit, for all weights as above and with no external premise. The explicit form of the extremal function is used inside the Lean proof but is not part of the final statement. The next term of the expansion and the short-interval asymptotics are proved only in the archived paper.

- [Archived paper](https://github.com/73is37backwards/loose-ends/blob/fe60fc6a7b565488b662e4ff084632d71a43ce5a/problems/hardy_finite_interval/paper.pdf)
- [Lean development](lean/Main.lean) · [Archived verification](https://github.com/73is37backwards/loose-ends/blob/9076ae0c418c068df6aed7a87d6968b6651fdea8/problems/hardy_finite_interval/verification.md) · [Numerical checks](scripts/check.py)
