# Verification

References to this result's paper (its sections, lemmas and theorem numbers) are to the archived version: [paper.pdf](https://github.com/73is37backwards/loose-ends/blob/fe60fc6a7b565488b662e4ff084632d71a43ce5a/problems/steinerberger_support_radius/paper.pdf).

Record for the [release gate](../../REVIEW.md).

## 1. Question and priority

**Correction, 26 December 2026.** The search described below missed an earlier result: Reshetnikov (28 November 2026) had already proved the sharp constant and the order for squares. The [problem page](README.md#prior-work) gives the reference and says what is left as new.

| Source statement | Result here |
| :--- | :--- |
| Steinerberger, *Some open problems* (6 January 2025), Problem 44, pp. 43–44: for a finite set $A$ of positive integers, how small can the support radius $r$ of $f\ge0$ on the circle be if $\widehat f$ vanishes on $A$; is there an estimate like $r\gtrsim(\sum_{a\in A} a^{-2})^{1/2}$, "or something along these lines"? | Sharp inequality $r\ge\frac1{\pi\sqrt2}(\sum_{a\in A} a^{-2})^{1/2}$ on $\mathbb R/\mathbb Z$. This is not the first affirmative answer. The smallest $r$ for a given $A$ is not determined. The source asks for support in the open interval $(-r,r)$; the closed interval is allowed here, which is more general. |
| Kozma–Oravecz (2002/03), Question 2: for the frequencies $\pm n^2$, $N\le n\le N+K$, is the asymptotic of the longest zero-free interval truly $O(1/N)$ or lower; is there an exact formula? | Two-sided bound with ratio $2e$ between the sides, hence the exact order, which is $1/N$ once $K\ge N$. The exact formula remains open. |

[Reshetnikov (28 November 2026)](https://github.com/VladimirReshetnikov/ProveIt/blob/2f9fb0b144d324c5ff7f4a810eaa76894d7752a7/Analysis/GeneralizedRiemannHypothesis/Article/sections/zfg.tex#L966-L1047) already gives the sharp constant and equality case; the [squares result](https://github.com/VladimirReshetnikov/ProveIt/blob/2f9fb0b144d324c5ff7f4a810eaa76894d7752a7/Analysis/GeneralizedRiemannHypothesis/Article/sections/zfg.tex#L815-L841) has the same uniform order. [Schubr (10 December 2026)](https://doi.org/10.5281/zenodo.25077002) independently gives the weaker constant $1/(4\sqrt2)$ and a density bound used here. The present contribution is an independent proof and Lean formalization; it is not the first solution.

The search was made on 22 December 2026 and repeated against the final statements. It covered arXiv, Semantic Scholar citations, OpenAlex, Zenodo, Formal Conjectures, GitHub pull requests and the web. That search missed Reshetnikov’s earlier result, identified by the subsequent audit above. The cited sources were read directly, and all external links were opened.

## 2. Mathematics: pass

A reviewer who did not develop the argument read the sources and the full manuscript and reconstructed the proof. No mathematical error was found. The reviewer also tested the zero sum rule, the one-zero lemma and the budget lemma on 6000 random atomic measures without finding a violation. The minor points raised concerned the justification that $G(\mathrm it)\ne0$, the hypothesis $T>0$, the proof of the Kozma–Oravecz bound, the comparison with Schubr's work and this record. They were addressed, and the reviewer rechecked the corrected passages. One point was left as it is: the manuscript has no author or date line. AI use is disclosed on the [problem page](README.md).

## 3. Formal and computational evidence: pass

| Paper | Lean, namespace `SteinerbergerSupport` |
| :--- | :--- |
| Theorem 1, finite and arbitrary $A$ | `sharp_inverse_square`, `sharp_inverse_square_set` |
| Theorem 1, equality | `equality_two_point`, for the explicit measure `twoPoint r` |
| Corollary 2, bound and optimality for odd integers | `steinerberger_bound`, `steinerberger_constant_optimal` |
| Theorem 3 (i), (ii) | `exists_pos_of_inverse_square`, `exists_pos_of_density` |
| Theorem 4, lower and upper bound | `squares_lower`, `squares_upper` |
| Proposition 12 | `exists_zero_of_length` |

- No mathematical premise is assumed. In `steinerberger_bound` the function lives on $\mathbb R$; a function on the circle supported in $[-r,r]$ with $r\le\frac12$ is extended by zero from one period.
- Not formalized: the rephrasing of Theorem 4 through the supremum $M(S)$, the first inequality of (4) as a statement about $M(S)$, and Remark 5. These are proved in the paper.
- The full repository build (`lake build`, 19961 jobs, pinned Lean 4.36.0 and Mathlib) completed. All eight modules here also compile with warnings treated as errors. The repository audit reports only standard axioms for 402 of 402 listed theorems; the ten declarations above use exactly `propext`, `Classical.choice` and `Quot.sound`.
- A second reviewer compared every statement with the Lean types. The review led to a stronger formal optimality statement (odd integers), an explicit extremal measure and more precise credit to Schubr. The reviewer confirmed these corrections and rejected one badly chosen numerical test, which was replaced as the reviewer proposed.
- [`scripts/check.py`](scripts/check.py) (numpy, scipy; a few seconds) ends with `All checks passed`. It solves linear programs for 1500 random frequency sets and eight near-extremal ones (truncations of the odd integers, where a measure exists within 2.1 percent of the bound for the shortest set and 0.25 percent for the longest), tests the kernel inequality on a grid, and brackets the critical radius for seven pairs $(N,K)$. As a negative control, the constant 2.2 in place of 2 is rejected. The programs only see measures on a grid and are supporting evidence, not proof.

## 4. Continuous integration: pass

Continuous integration, including the build and the global axiom audit, passed on [the pull request](https://github.com/73is37backwards/loose-ends/pull/73) before merging.
