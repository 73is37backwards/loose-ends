# Critical weighted logarithmic density of primitive sets

**Source:** [Kucheriaviy (2024), arXiv:2406.05896v1](https://arxiv.org/abs/2406.05896v1), §1.5, fourth question; [JNT (2026)](https://doi.org/10.1016/j.jnt.2025.08.004).\
**Status:** Proved; the asymptotic of $D_2(N)$, with the finite optimizer and critical window.

## Statement and result

A set is primitive if no distinct member divides another. Write $h_z(n)=\frac{z^{\Omega(n)}}{n}$, where $\Omega$ counts prime factors with multiplicity. For $z>0$, let $D_z(N)$ be the maximum of $\frac{\sum_{a\in A}h_z(a)}{\sum_{n\le N}h_z(n)}$ over primitive subsets of $\{1,\ldots,N\}$. The source asks for the asymptotic of $D_2(N)$.

For every $z\ge2$ and $N\ge1$, the interval $(N/2,N]$ attains the exact finite maximum; in particular, $D_2(N)\sim\frac{3\log 2}{\log N}$.

More generally, put $L=\frac{\log N}{\log 2}$ (base-two logarithm). If $z_N>0$ and $L\log\frac{z_N}{2}\to a\in\mathbb R$, then

$$L D_{z_N}(N)\to \max(a,0)+\frac{1}{\int_0^1 e^{at}(1-t)^2\,dt}.$$

## Prior work

Kucheriaviy's Theorem 7B gives the order $\frac{1}{\log N}$, without the leading constant. [Ahlswede–Khachatrian–Sárközy (2004)](https://doi.org/10.1016/j.jnt.2004.07.011) treat general multiplicative weights: their Proposition and Theorem 4 give lower bounds, not this optimizer. [Vaseghi (2026)](https://doi.org/10.5281/zenodo.24541057) claims a result about the different infinite weighted Erdős sum. No equivalent critical-density result was found.

## Verification and files

[Lean](lean/main.lean) checks the finite maximum unconditionally and the limiting results with explicit published premises. The premises are $\sum_{n\le N}\frac{2^{\Omega(n)}}{n}\sim c(\log N)^3$ for a positive constant $c$ (Lemma 6.2) and $\prod_{p\le N}(1-\frac{1}{p})^{-1}=O(\log N)$ (Lemma 7.1, from Rosser–Schoenfeld), used only for the critical window. All new steps are formalized.
