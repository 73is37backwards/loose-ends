# Finite sections of integral operators with homogeneous kernels

**Source:** J. J. Bolmarcich, *The behavior of the maximum value of finite sections of a class of bilinear forms*, J. Math. Anal. Appl. 56 (1976), 84–101 ([doi](https://doi.org/10.1016/0022-247X(76)90009-3)), Conjecture on p. 87.

**Status:** Solved, for integral operators and for finite sums, with the conjectured error terms.

## Statement and result

Let $p>1$, $\frac1p+\frac1q=1$, and let $K\ge0$ be measurable and homogeneous of degree $-1$. Let $M,\delta,\gamma$ be the integrals of $K(1,t)t^{-1/p}(\ln t)^j$ over $(0,\infty)$ for $j=0,1,2$, with $0<M<\infty$ and $\gamma<\infty$. If the third absolute logarithmic moment is also finite and $K(1,t)t^{-1/p}$ satisfies a decay condition, Bolmarcich proved that the norm on an interval of logarithmic length $L$ is $M-cL^{-2}+O(L^{-3})$ with $c$ known up to a factor, and conjectured the value of $c$. We prove, with $L=\ln(b/a)\to\infty$ and without the decay condition:

- **Integral operators.** The norm of $f\mapsto\int_a^bK(\cdot,y)f(y)\,dy$ on $L_p(a,b)$ is $M-\frac{2\pi^2}{pq}\bigl(\gamma-\frac{\delta^2}M\bigr)L^{-2}+o(L^{-2})$. If the third absolute logarithmic moment is finite, the error is $O(L^{-3})$.
- **Finite sums.** If $K$ is nonincreasing in each variable, the norm of the matrix $(K(i,j))_{i,j\le n}$ on $\ell_p$ has the same second term with $L=\ln n$, for example for Hilbert's matrix $1/(i+j)$. If the third absolute moment is finite, the error is $O(\ln^{-3}n)$.

## Prior work

- Bolmarcich (1976) proved the expansion with a constant between $\frac{\pi^2}{\max(p,q)}$ and $\frac{\pi^2}2$ in place of $\frac{2\pi^2}{pq}$. This gives the coefficient for $p=2$. He stated the same for sums with decreasing kernels; the comparison he uses appears to give only the error $O(\ln\ln n/\ln^3n)$ there.
- For $p=2$, de Bruijn and Wilf (1962) treated Hilbert's matrix, [Wilf (1970)](https://doi.org/10.1007/978-3-642-86712-5) symmetric decreasing kernels with error $O(\ln\ln n/\ln^3n)$, and Widom (1961) the largest eigenvalues of convolution operators with even kernels on long intervals. For $1/\max(i,j)$ and $p=2$, Štampach ([arXiv:2202.04116](https://arxiv.org/abs/2202.04116)) removed the factor $\ln\ln n$ and found the next term.
- Benyamine ([thesis, 2022](https://theses.hal.science/tel-03875875)) applied Bolmarcich's theorem, with its undetermined constant, to a multiplicative form of Hilbert's inequality.
- For Hardy's kernel, which is not decreasing, the coefficient for sums was proved by [Ackermans (1964), p. 78, formula (1)](https://doi.org/10.6100/IR9599); see also [arXiv:2612.13332](https://arxiv.org/abs/2612.13332v3). An exact formula for the norm on an interval is in [hardy_finite_interval](../hardy_finite_interval).

## Verification and files

Lean proves the second term for integral operators, uniformly in $a$, and for finite sums, with no external premise. The error bounds $O(L^{-3})$ and $O(\ln^{-3}n)$ and the value for Hilbert's matrix are proved only in the archived paper.

- [Archived paper](https://github.com/73is37backwards/loose-ends/blob/fe60fc6a7b565488b662e4ff084632d71a43ce5a/problems/homogeneous_finite_sections/paper.pdf)
- [Lean development](lean/Main.lean) · [Verification](verification.md) · [Numerical checks](scripts/check.py)
