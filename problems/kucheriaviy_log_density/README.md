# Weighted logarithmic density of primitive sets

**Source:** [Kucheriaviy (2024), arXiv:2406.05896v1](https://arxiv.org/abs/2406.05896v1), §1.5, fourth question; [JNT (2026)](https://doi.org/10.1016/j.jnt.2025.08.004).\
**Status:** Proved; exact critical asymptotic, finite optimizer and moving-parameter phase limits.

## Statement and result

A set is primitive if no distinct member divides another. Let $h_z(n)=z^{\Omega(n)}/n$ ($\Omega$ counts prime factors with multiplicity), and let $D_z(N)$ maximize $\frac{\sum_{a\in A}h_z(a)}{\sum_{n\le N}h_z(n)}$ over primitive subsets of $\{1,\ldots,N\}$. For $z\ge2$, $(N/2,N]$ attains the exact finite maximum. In particular $D_2(N)\sim3\log 2/\log N$, answering the source question.

For a positive moving weight $z=z_N$, put $T=\log\log N$, $L=\log N/\log 2$, $r=z/2$, and $\sigma=\sqrt{zT}$.

- If $zT\to\ell\ge0$, then $D_z(N)\to\max_{k\ge0}e^{-\ell}\ell^k/k!$ (with $0^0=1$).
- If $z<2$, $zT\to\infty$ and $(1-r)L\to\infty$, write $\lambda=(1-r)\sigma$. If $\lambda\to0$, then $D_z(N)\sim1-r$; if $\lambda\to\infty$, then $\sigma D_z(N)\to1/\sqrt{2\pi}$. If $\lambda\to\lambda_0\in(0,\infty)$, the latter limit is the maximum over $y\in\mathbb R$ of $\int_0^\infty\lambda_0 e^{-\lambda_0 t}\phi(y-t)\,dt$, where $\phi$ is the standard normal density.
- If $L\log r\to a\in\mathbb R$, then $LD_z(N)\to\max(a,0)+\frac{1}{\int_0^1e^{at}(1-t)^2\,dt}$.
- If $z\ge z_0$ for a fixed $z_0>2$, or $z\to2^+$ with $L\log r\to\infty$, then $D_z(N)\sim1-1/r$ and $1-D_z(N)\sim1/r$.

For $z\ge2$, multiplying each $a$ by the largest power of $2$ that keeps it at most $N$ maps a primitive set injectively into $(N/2,N]$ without lowering weights. For $z<2$, the proof reduces primitive sets to weighted rank layers on small primes and bounds the discarded large-prime mass separately.

## Prior work

The source proves the fixed subcritical asymptotic (Theorem 7A), the critical order (7B) and a supercritical lower bound (7C). [Ahlswede–Khachatrian–Sárközy (2004)](https://doi.org/10.1016/j.jnt.2004.07.011) give lower bounds for general multiplicative weights. The weighted rank argument reconstructs [Harper’s product theorem (1974)](https://doi.org/10.1016/0097-3165(74)90027-2); [Martinevski (2026), Lemma 7.3 and Corollary 7.5](https://hexagonmath.org/2612.10583v1) also use normalized increasing chains, for an infinite Dirichlet measure. [Koukoulopoulos–Lamzouri–Lichtman (2025), Theorem 4.1](https://arxiv.org/abs/2502.09539) give a related order bound. [Kaled (2026)](https://hexagonmath.org/2612.12153v1) studies translated infinite sums, and [Vaseghi (2026)](https://doi.org/10.5281/zenodo.24541057) the different weighted Erdős sum. No equivalent finite moving-density limits were found.

## Verification and files

[Lean](lean/main.lean) checks the finite optimizer and all stated regimes. Explicit published inputs: Kucheriaviy Lemma 6.2 for $D_2$, Lemmas 6.2 and 7.1 for the critical window, [Rosser–Schoenfeld (1962), pp. 69–70, (3.17), (3.18), (3.24)](https://denisevellachemla.eu/Rosser-Schoenfeld-1962.pdf#page=7) for prime sums, and the univariate Poisson local limit from [Ouimet (2021), (2.1)–(2.2)](https://doi.org/10.1016/j.jmaa.2021.125033) for positive and infinite limits of $\lambda$. All new steps are formalized; the supercritical regime bounded away from two is premise-free.
