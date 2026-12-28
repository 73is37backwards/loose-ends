# The sharp constant in Steinerberger's support question

**Source:** S. Steinerberger, *Some open problems* (version of 6 January 2025), [Problem 44, pp. 43–44](https://web.archive.org/web/20250520163530/https://faculty.washington.edu/steinerb/openproblems.pdf). Theorem 4 of the archived paper concerns [Kozma–Oravecz, Question 2](https://doi.org/10.14321/realanalexch.28.2.0447).\
**Status:** Already known; proved again here and checked in Lean. The optimal constant $1/(\pi\sqrt2)$ and the order of magnitude in Kozma–Oravecz's Question 2 are due to [Reshetnikov (28 November 2026)](https://github.com/VladimirReshetnikov/ProveIt/blob/2f9fb0b144d324c5ff7f4a810eaa76894d7752a7/Analysis/GeneralizedRiemannHypothesis/Article/sections/zfg.tex). An exact formula remains open.

## Statement and result

Let $A$ be a finite set of positive integers and let $f\ge0$ on the circle $\mathbb R/\mathbb Z$ have positive integral, support in $[-r,r]$ and $\widehat f(a)=0$ for all $a\in A$. Steinerberger asks how small $r$ can be, and whether $r\gtrsim(\sum_{a\in A}a^{-2})^{1/2}$. We prove

$$r\ \ge\ \frac{1}{\pi\sqrt2}\Bigl(\sum_{a\in A}\frac1{a^2}\Bigr)^{1/2},$$

and the constant cannot be improved. More generally, if the cosine transform of a probability measure on $[-r,r]$ vanishes on a set $A\subset(0,\infty)$, then $\sum_{a\in A}a^{-2}\le r^2/2$, with equality for the symmetric two-point measure when $A$ consists of all positive zeros of its transform.

By duality this gives cosine polynomials with prescribed frequencies that are positive on long intervals. Combined with Schubr's density bound, the longest zero-free interval for the frequencies $\pm N^2,\dots,\pm(N+K)^2$ has length between $\frac{\min(N,K)+1}{4eN^2}$ and $\frac{\min(N,K)+1}{2N^2}$. An exact formula for the smallest $r$ in terms of a general $A$ is not given.

## Prior work

- [Reshetnikov, ProveIt repository (28 November 2026)](https://github.com/VladimirReshetnikov/ProveIt/blob/2f9fb0b144d324c5ff7f4a810eaa76894d7752a7/Analysis/GeneralizedRiemannHypothesis/Article/sections/zfg.tex) proves the sharp inequality with the constant $1/(\pi\sqrt2)$, a better constant for each size of $A$, the equality case (theorems “Sharp support uncertainty” and “Sharp reciprocal moments of zero heights”) and the uniform order for squares. It appeared before Schubr's note and before this page (22 December).
- [Schubr (2026)](https://doi.org/10.5281/zenodo.25077002) proves the inverse-square estimate with constant $1/(4\sqrt2)$ and the density bound $r\ge\frac1{2T}\sum_{a<T}\log(T/a)$, both by Jensen's formula, and notes that the constant is not optimized.
- [Kozma–Oravecz (2002/03)](https://arxiv.org/abs/math/0601021) prove the upper bound $\sum_{s\in S}1/(4|s|)$ for zero-free intervals, an exact formula for blocks of consecutive integers, and ask the question about squares.
- [Steinerberger (2024)](https://arxiv.org/abs/2301.07031) extends the upper bound to other settings.

## Verification and files

Lean checks the inequality for finite and infinite $A$, the equality case, the circle version with its optimal constant, both existence criteria for positive polynomials, and both bounds for squares, with no external premise. The rephrasing in terms of the supremum of zero-free lengths and the comparison remarks are proved only in the archived paper.

- [Archived paper](https://github.com/73is37backwards/loose-ends/blob/fe60fc6a7b565488b662e4ff084632d71a43ce5a/problems/steinerberger_support_radius/paper.pdf)
- [Lean development](lean/Main.lean) · [Archived verification](https://github.com/73is37backwards/loose-ends/blob/9076ae0c418c068df6aed7a87d6968b6651fdea8/problems/steinerberger_support_radius/verification.md) · [Numerical checks](scripts/check.py)
