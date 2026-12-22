# Verification

Record for the [release gate](../../REVIEW.md). Each gate is marked pass, not applicable or blocked.

## 1. Question and priority: pass

| Source statement | Result here |
| :--- | :--- |
| Steinerberger (2019), §1.3, and *Some open problems* (6 January 2025), Problem 27, pp. 29–30: for i.i.d. nonnegative $X,Y$ with a density, is $R(z)\ge2z/\mathbb EX$, or $R(z)\ge(2\log2)z/\mathrm{med}(X)$, for some $z>0$? | Not settled here. Refuted by OpenAI Codex and Davis (November 2026), who also prove smaller constants for some $z$. |
| Same place: is the growth linear in $z$; if not, what is it? | Read as a question on arbitrarily large $z$. For nondecreasing $\varphi=o(z)$, some law of finite mean has $R=O(\varphi)$ if and only if $\int^\infty\varphi^{-2}<\infty$. Without a finite mean, a criterion for each law when the integral diverges and $\varphi$ is doubling. |

The closest antecedent is the [integral test for convex log-tails](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/steinerberger-feldheim-tail/CONVEX-HAZARD-RATE.md) of Codex and Davis. New here are the necessity of the integral condition without convexity, nonatomicity or doubling, and the criterion for a single law. Sufficiency is essentially theirs, as the paper explains.

The search was made on 22 December 2026 and repeated against the final statements. It covered arXiv, Semantic Scholar citations of the two source papers, Zenodo, GitHub code and issues, and the web. In the last pass the citation service refused the query for one of the two papers, which had been answered in the first pass. Two proofs of the qualitative weighted conjecture of Feldheim and Feldheim were found; neither gives a rate. No earlier proof of the added statements was found. This is not a guarantee of priority.

## 2. Mathematics: pass

A reviewer who did not develop the argument reconstructed every proof from the manuscript, including the cases of atoms, discontinuous $\varphi$ and bounded $\varphi$, and tried lattice laws as counterexamples. No mathematical error was found. The reviewer objected to missing credit for two lemmas of Feldheim and Feldheim and to an overstated novelty claim for Theorem 1(ii). Both objections were checked against the sources and accepted, and the reviewer rechecked the corrected text.

## 3. Formal and computational evidence: pass

| Paper | Lean, namespace `FeldheimRate` |
| :--- | :--- |
| Ratio $R$, tail $T$ | `ratio` (`num`, `den`), `tail` |
| Theorem 1 (i), (ii) | `frequently_gt_of_integrable`, `exists_law_of_integrable` |
| Theorem 2 | `ratio_isBigO_iff` |
| Equivalence in the abstract | `exists_isBigO_iff_integrable` |
| Bounds (2), (3), (4) | `ratio_le`, `num_ge` with `den_eq`, `ratio_ge_double` |
| Lemmas 5, 6, 7 | `log_ratio_le`, `ratio_ge_window`, `exists_window` |
| Lemmas 8, 9 | `not_eventually_le`, `linear_hazard` |

- No mathematical premise is assumed. Unbounded support is stated as $T(z)>0$ for all $z$, and finite mean as integrability of the identity.
- Not formalized: the examples of rates after Theorem 1, Remark 3 beyond the bound (2), and the comparison with prior work in Remark 4.
- The full repository build (`lake build`, 19971 jobs, pinned Lean 4.36.0 and Mathlib) completed. All five modules here also compile with warnings treated as errors. The repository audit reports only standard axioms for 406 of 406 listed theorems; the four theorems in the first rows use exactly `propext`, `Classical.choice` and `Quot.sound`.
- A second reviewer compared every statement with the Lean types and found no defect of correspondence. The reviewer asked for stronger numerical controls, which were added and rechecked.
- [`scripts/check.py`](scripts/check.py) (numpy; about a second) ends with `All checks passed`. It tests the window inequality on random laws with atoms, compares the integral formula for $R$ with a direct evaluation, and evaluates the construction for $\varphi(z)=\sqrt z\log z$. Three negative controls fail as they should. This is supporting evidence, not proof.

## 4. Manuscript and repository: pass

The PDF was built from the final source with Tectonic, without warnings or unresolved references, and all five pages were inspected. The statements in the abstract, theorems, README, results index and Lean files were compared. Relative and external links were checked. The final diff was inspected: apart from this directory it only adds one import and four lines to `.github/axioms.lean` and one row to `RESULTS.md`; there are no scratch files or build products.

## 5. Release: pass

Continuous integration, including the build and the global axiom audit, passed on [the pull request](https://github.com/73is37backwards/loose-ends/pull/74) before merging.
