# Verification

Record for the [release gate](../../REVIEW.md). Each gate is marked pass, not applicable or blocked.

## 1. Question and priority: pass

| Source statement | Result here |
| :--- | :--- |
| Bolmarcich (1976), conjecture on p. 87, integral operators: under the hypotheses of his Theorem 1 the norm on an interval of logarithmic length $L$ is $M-\frac{2\pi^2}{pq}(\gamma-\delta^2/M)L^{-2}+O(L^{-3})$ | Proved, Theorem 1(ii), without his hypothesis (3). With a finite second moment only, the error is $o(L^{-2})$, Theorem 1(i) |
| The same for finite sums with a decreasing kernel | Proved, Theorem 2, with the conjectured error $O(\ln^{-3}n)$. With a finite second moment only, the second term is proved without a rate |

The source was read in full. (The exponent $-3$ in the error term of the printed conjecture, $(1/\log n)^{-3}$, is read as a misprint for $3$, as in his Theorem 1.) Its Theorem 1 gives the expansion with a constant known only up to a factor. For $p=2$ it determines the coefficient; for symmetric kernels this case goes back to Widom, de Bruijn and Wilf. New here are the coefficient for $p\ne2$, the test functions that give it, and the error for sums, which in the theorem of Wilf for $p=2$, as quoted in the source, is $O(\ln\ln n/\ln^3n)$. The upper bound uses the same form of Schur's test as the source.

The searches were made on 22 December 2026 and repeated against the final statements. They covered arXiv, the four papers that cite Bolmarcich according to OpenAlex, Zenodo, GitHub code and issues, the names of the problems in one public collection of solved problems, and the web, including norms of truncated convolution operators. No proof for $p\ne2$ was found. The closest later work, the thesis of Benyamine (2022), states Bolmarcich's theorem with the constant still undetermined (Theorems 2.13 and 3.7; its introduction, the statements of its Chapter 2 and its section on $\ell^p$ were read). For $p=2$, Otte (2005) and Štampach (2022) quote the error for sums with the factor $\ln\ln n$; Štampach removes it for $1/\max(i,j)$ only. The works of de Bruijn–Wilf, Widom and Wilf were not read in the original; what is said about them follows Bolmarcich, Gadjev, Gao, Otte and Štampach. The subsequent audit of 23 December checked Ackermans directly (p. 78, formula (1), with reciprocal exponent and the input raised to the $p$th power). The Bolmarcich publisher link was unavailable during this subsequent review; the original-source comparison above records the earlier review. This is not a guarantee of priority.

## 2. Mathematics: pass

A reviewer who did not develop the argument reconstructed every step, including the order in which the constants are chosen, the end points, the remainder with only a third moment and the sign of the cubic term for the adjoint. With independent code the reviewer checked that the test functions satisfy both inequalities of Schur's test for a skew kernel, and that they fail without the correction. No mathematical error was found. The reviewer asked for the moment hypotheses in the abstract and the index, fuller credit to Bolmarcich and Widom, and one clearer estimate. All were accepted and corrected.

The proof of the error term for sums (Lemma 6 and the second part of the proof of Theorem 2) was added after that review and reviewed separately by the same reviewer: the extension of the test functions, both signs of the shift, the monotonicity, the passage from sums to integrals and the end points. With independent code the reviewer checked both discrete inequalities for a kernel that is not symmetric, on sampled rows and columns with $n=\mathrm e^{500}$. No error was found.

## 3. Formal and computational evidence: pass

| Paper | Lean, namespace `HomogeneousSections` |
| :--- | :--- |
| Norms on $L_p(a,b)$ and of the matrix | `opNorm`, `sectionNorm` |
| $M,\delta,\gamma$ and the coefficient | `logMoment`, `coefficient` |
| Reduction to convolutions | `opNorm_eq_convNorm`, `integral_logKernel` |
| Lower and upper bound with $o(L^{-2})$ | `eventually_le_convNorm`, `eventually_convNorm_le`, `tendsto_convNorm` |
| Lemma 5 | `opNorm_le_of_schur` |
| Theorem 1(i), uniformly in $a$ | `tendsto_opNorm` |
| Inequalities (9), limit in Theorem 2 | `opNorm_le_sectionNorm`, `sectionNorm_le_opNorm`, `tendsto_sectionNorm` |

- No mathematical premise is assumed.
- Not formalized: Theorem 1(ii), the error term in Theorem 2, and the evaluation for Hilbert's kernel.
- The full repository build (`lake build`, 19997 jobs, pinned Lean 4.36.0 and Mathlib) completed. The seven modules here also compile with warnings treated as errors. The repository audit reports only standard axioms for 416 of 416 listed theorems.
- A reviewer who did not write the Lean code compared the statements with the paper, including the exponents, the treatment of infinite values and the uniformity in $a$, and found them faithful and not vacuous. The reviewer asked for the hypotheses of the source to be stated, a derivation of the constant for Hilbert's kernel, a narrower description of one numerical check, and the removal of an unused lemma. All were accepted, and the build was repeated afterwards.
- [`scripts/check.py`](scripts/check.py) (numpy and scipy; about 15 seconds) ends with `All checks passed`. It computes the norm for four kernels and three exponents, compares the limit with the prediction, checks that $L^3$ times the error stays bounded, tests the error for sums with $n$ up to $\mathrm e^{200}$ for two kernels, and rejects the two extreme coefficients allowed by the theorem of 1976. This is supporting evidence, not proof.

## 4. Manuscript and repository: pass

The PDF was built from the final source with Tectonic, without warnings or unresolved references, and all seven pages were inspected. The statements in the abstract, theorems, README, results index and Lean files were compared. Links were checked. Apart from this directory, the change adds one import and three lines to `.github/axioms.lean` and one row to `RESULTS.md`, and replaces one sentence in the [page on Hardy's kernel](../hardy_finite_interval/README.md) by a link here.

## 5. Release: pass

Continuous integration, including the build and the global axiom audit, passed on [the pull request](https://github.com/73is37backwards/loose-ends/pull/76) before merging.
