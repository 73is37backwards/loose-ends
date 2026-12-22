# Verification

Record for the [release gate](../../REVIEW.md). Each gate is marked pass, not applicable or blocked.

## 1. Question and priority: pass

| Source statement ([arXiv:1311.6845v4](https://arxiv.org/abs/1311.6845v4)) | Result here |
| :--- | :--- |
| Conjecture after Theorem 2.1 and (2.1): for bounded intervals, neither contained in the other, $\lVert Hf\rVert_{L^2(J)}\ge c_1\exp(-c_2\lVert f'\rVert_{L^1(I)}/\lVert f\rVert_{L^2(I)})\lVert f\rVert_{L^2(I)}$ | False for every such pair, Theorem 1(ii) with $p=1$, already for $f\in C^1_c(I)$ |
| Theorem 2.4: the same with the ratio squared | Optimal, Theorem 1(ii); reproved in Theorem 1(i) |
| Theorem 2.2: the same with $\lVert f'\rVert_{L^2(I)}$ | Reproved. The optimal power for every $p\in[1,\infty]$ is in Theorem 1 |
| Corollary 2.1: reconstruction rate $\lvert\log\delta\rvert^{-1/2}$ | Optimal, Corollary 2 |

The introduction, the statements and the proofs of Theorems 2.2 and 2.4 in the source were read. The question (2.5) of the source is not addressed. The powers for $1<p<2$ are not in the source.

The searches were made on 22 December 2026 and repeated against the final statements. They covered arXiv, the web, Zenodo, GitHub code and issues, three public collections of solved problems, and the works that cite the source according to Semantic Scholar. The text of the citing papers available on arXiv was searched for the conjecture; one of them, by Jaming, Pozzi and Wick, repeats it, and none settles it. This is not a guarantee of priority.

## 2. Mathematics: pass

A reviewer who did not develop the argument reconstructed every step: the function $\varphi$ and its constants, the behaviour at the end points, both ranges of $p$ with uniform constants, Proposition 6, the four steps of the lower bound including overlapping and adjacent intervals, and both bounds of Corollary 2. The reviewer also compared the refutation with the conjecture as printed, and repeated the main estimates with independent code. No mathematical error was found. The reviewer asked for an absolute value in one integral, the citation of García-Ferrero and Rüland, the exact condition on the intervals in the results index, and the remark that the source already states sharpness for $p=2$. All were accepted and corrected.

## 3. Formal and computational evidence: pass

| Paper | Lean, namespace `TruncatedHilbert` |
| :--- | :--- |
| Hilbert transform as a principal value | `hilbert`, `hilbert_eq_integral` |
| The function $\varphi$ and its derivative | `bump`, `bump'`, `hasDerivAt_bump` |
| Lemma 5 | `integral_bump_mul_pow`, `le_integral_bump_sq`, `integral_abs_bump'_le`, `abs_bump'_le` |
| Inequality (6) | `abs_hilbert_bumpAt_le` |
| Theorem 1(ii), $1\le p\le2$, constants depending on $p$ | `exists_family`, `eventually_exists_small_hilbert` |
| The conjecture is false | `not_exponential_total_variation` |

- No mathematical premise is assumed.
- Not formalized: Theorem 1(i), Theorem 1(ii) for $p>2$ and the uniformity of its constants in $p$, Proposition 6 and Corollary 2.
- The full repository build (`lake build`, 20005 jobs, pinned Lean 4.36.0 and Mathlib) completed. The four modules here also compile with warnings treated as errors. The repository audit reports only standard axioms for 419 of 419 listed theorems.
- A reviewer who did not write the Lean code compared the statements with the paper and the source, including the intervals, the class of functions, the order of quantifiers, and the values that Mathlib assigns to divergent integrals and non-measurable functions, and found them faithful and not vacuous. The reviewer asked for a more exact description of what Lean covers and the removal of an unused lemma. Both were done, and the build was repeated.
- [`scripts/check.py`](scripts/check.py) (numpy, scipy and mpmath; a few seconds) ends with `All checks passed`. It checks the orthogonality and norms of $\varphi$, computes $Hf$ at one point with 220 digits and finds that $-\log|Hf|$ grows like a power of the ratio that approaches 2, checks the powers of $n$ for several $p$, and tests Proposition 6 and the sharpness of its power. As controls, the orthogonality fails for a low frequency, and the power is 1 without localisation. This is supporting evidence, not proof.

## 4. Manuscript and repository: pass

The PDF was built from the final source with Tectonic, without warnings or unresolved references, and all six pages were inspected. The statements in the abstract, theorems, README, results index and Lean files were compared, and links were checked. Apart from this directory, the change adds one import and three lines to `.github/axioms.lean` and one row to `RESULTS.md`.

## 5. Release: pass

Continuous integration, including the build and the global axiom audit, passed on [the pull request](https://github.com/73is37backwards/loose-ends/pull/77) before merging.
