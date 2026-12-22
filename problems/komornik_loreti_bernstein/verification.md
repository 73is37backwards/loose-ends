# Verification

Record for the [release gate](../../REVIEW.md). Each gate is marked pass, not applicable or blocked.

## 1. Question and priority: pass

| Source statement ([arXiv:1003.1278v1](https://arxiv.org/abs/1003.1278v1)) | Result here |
| :--- | :--- |
| Conjecture 2.1: $(\lambda_n)_{n\in\mathbb Z}$ strictly increasing, $\lambda_{n+M}-\lambda_n\ge\pi$, finite real $(a_n)$, $G(x)=\sum a_nH^M(x+\lambda_n)$; then $\int\lvert G'\rvert^2\le M^2\int\lvert G\rvert^2$ | Proved for every $M\ge1$, Theorem 1 |
| Sections 3 and 4: the cases $M=1$ and $M=2$ | Included |
| Lemma 4.1: reduction to a quadratic form | Used, with proof, as Lemma 6 |

The whole source was read. The optimality of the constant and of the gap condition is not discussed there.

The searches were made on 22 December 2026 and repeated against the final statements. They covered arXiv, the web, Zenodo, GitHub code and issues, public collections of solved problems, and OpenAlex, which lists no work that cites the source. Semantic Scholar did not answer. For Theorem 3 the literature on powers of the cosine kernel and on trigonometric splines was searched. The known result, essentially due to Schoenberg, concerns determinants of bounded order without a gap condition. This is not a guarantee of priority.

## 2. Mathematics: pass

A reviewer who did not develop the argument reconstructed every step: the kernel with eliminated nodes, its continuity and derivative, the induction for the determinants, the limit $\alpha\to p$, the reduction to principal minors, the remark on real exponents, and both parts of Theorem 2, including $M=1$. The reviewer also tested Theorem 3 with 80 digits on 125,481 determinants and Theorem 1 on about 42,000 configurations with independent code. No error was found. The reviewer asked to state that total positivity here means nonnegative minors, and for a more exact attribution to Schoenberg. Both were done.

## 3. Formal and computational evidence: pass

| Paper | Lean, namespace `KomornikLoreti` |
| :--- | :--- |
| The function $H$ | `H`, `H_pow` |
| The kernel $N_C$ and Lemma 4 | `ker`, `continuousAt_ker_of_active`, `continuousAt_ker_of_not_active`, `hasDerivAt_ker_div` |
| Proposition 5 | `det_ker_nonneg` |
| Theorem 3, real $\alpha>p$ and $\alpha=p$ | `det_cos_rpow_nonneg`, `det_cosPow_nonneg` |
| Lemma 6 | `integral_dcosPow_mul` |
| Andréief's identity (sign only) and the criterion by minors | `det_gram_nonneg`, `posSemidef_of_minors` |
| Theorem 1 | `komornik_loreti` |

- No mathematical premise is assumed.
- Not formalized: Theorem 2 and Remark 7.
- For $M=1$ the function $G$ is not differentiable at finitely many points, where Lean's `deriv` takes the value zero. This does not affect the integral.
- The full repository build (`lake build`, 20017 jobs, pinned Lean 4.36.0 and Mathlib) completed. The six modules here also compile with warnings treated as errors. The repository audit reports only standard axioms for 422 of 422 listed theorems.
- A reviewer who did not write the Lean code compared the statements with the paper and the source, and compiled proofs that both integrands are integrable and that the hypotheses can be satisfied. The reviewer found no error in the statements, and asked for a separate theorem for real exponents and for determinants of higher order in the script. Both were added, and the build and the script were repeated.
- [`scripts/check.py`](scripts/check.py) (numpy; a few seconds) ends with `all checks passed`. It tests the sign of the determinants for eight exponents, the positivity of the quadratic form and Lemma 6, and the sharpness of the constant. As controls, negative determinants appear, and the ratio exceeds $M^2$, when one more node is allowed in an interval of length $\pi$. This is supporting evidence, not proof.

## 4. Manuscript and repository: pass

The PDF was built from the final source with Tectonic, without warnings or unresolved references, and all five pages were inspected. The statements in the abstract, theorems, README, results index and Lean files were compared, and links were checked. Apart from this directory, the change adds one import and three lines to `.github/axioms.lean` and one row to `RESULTS.md`.

## 5. Release: pass

Continuous integration, including the build and the global axiom audit, passed on [the pull request](https://github.com/73is37backwards/loose-ends/pull/78) before merging.
