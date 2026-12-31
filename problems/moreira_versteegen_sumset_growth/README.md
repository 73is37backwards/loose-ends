# Moreira–Versteegen: growth of higher-order sumsets

**Source:** [Moreira–Versteegen (2026), Question 9.6, p. 17 and equation (3)](https://arxiv.org/abs/2612.30790v1).\
**Status:** Proved for every positive integer $k$; Lean deduction from explicit qualitative ergodic-theory inputs.

## Statement and result

Let $A\subseteq\mathbb{N}$ have positive ordinary upper density and let $H:\mathbb{N}\to\mathbb{N}$ be positive and satisfy $H(N)/N\to0$. For every $k\ge1$ there are pairwise disjoint infinite sets $B_1,\ldots,B_k$ with $B_1+\cdots+B_k\subseteq A$ and

$$\limsup_{N\to\infty}\frac{|B_i\cap[1,N]|}{H(N)}=\infty\qquad(1\le i\le k).$$

The large ratios need not occur at the same endpoints for different summands.

## Prior work

[Kra–Moreira–Richter–Robertson (2024)](https://doi.org/10.1090/jams/1030) proved the qualitative all-$k$ theorem. Moreira–Versteegen established individual growth for two summands (Theorems 1.4 and 3.2). [Hernández and Hetzel (2026)](https://arxiv.org/abs/2606.07310) showed that no growth rate can be guaranteed for the smaller of two summands at every large $N$, so the separate limsups matter. We adapt [Li–Su (2026), §2](https://arxiv.org/abs/2610.39637v1), preserving the original prefix endpoints when selecting ergodic components and rebasing rotation coordinates, then adding entire finite return batches. No earlier proof of the growth statement for all $k$ was found.

## Verification and files

[Lean](lean/main.lean) checks the source statement and all new quantitative deductions. Explicit premises are separability of continuous functions, ergodic decomposition and Birkhoff's theorem, and Li–Su's qualitative relative-product, generic-pair, support and correlation facts (Lemmas 2.6(d), 2.8(c), 2.13–2.15, 2.17, 2.19 and proofs of Propositions 2.22–2.23). These inputs are not independently formalized here; the precise interfaces and references are in the Lean code. No simultaneous-growth hypothesis or growth-aware correspondence principle is assumed.
