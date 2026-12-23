# Verification

Record for the [release gate](../../REVIEW.md). Each gate is marked pass, not applicable or blocked.

## 1. Question and priority: pass

| Source statement (Páles, [Ann. Math. Sil. 22 (2008)](https://journals.us.edu.pl/index.php/AMSIL/article/view/14054), p. 95) | Result here |
| :--- | :--- |
| $M=(M_n)$ quasi-arithmetic on $\mathbb R_+$ and $\varepsilon$-multiplicative; is there $p\in\mathbb R$ with $\varepsilon\le H_{p,n}(x)/M_n(x)\le1/\varepsilon$ for all $n$ and $x\in\mathbb R_+^n$? | Yes, with the same $\varepsilon$: Theorem 1 |
| The case $\varepsilon=1$ | Known, stated in the source |

The definition of $\varepsilon$-multiplicative means is that of the source. The source writes "for some $\varepsilon\ge0$" in its question but defines multiplicativity only for $\varepsilon>0$; no reciprocal is defined at zero. For $\varepsilon>1$ no mean satisfies the hypothesis. Theorem 2 is the same statement for certainty equivalents.

The searches were made on 23 December 2026, for the statement on means and for the additive form. They covered the web, arXiv, Crossref, OpenAlex, Zenodo, GitHub code and issues, and the later reports of the same seminar. The closest result found is the theorem of Mu, Pomatto, Strack and Tamuz (2024) on exactly additive monotone statistics; it does not treat approximate additivity. No earlier answer was found. This is not a guarantee of priority.

## 2. Mathematics: pass

A reviewer who did not develop the argument compared the paper with the source and reconstructed every lemma, the proposition, both theorems and the remarks. The points checked include the constant $\eta$ in Lemma 3, the weights and the chain of inequalities in Lemma 4, the end points in Lemma 6, the three cases of the uniqueness claim in Proposition 7, and the density argument for Theorem 1. No error was found. With independent code the reviewer looked for counterexamples among generators with slowly varying factors, bounded generators and generators of faster growth, and found none. The reviewer asked for the normalization in the theorem of Mu et al., for the case $\varepsilon=0$ to be stated more fully, and for a more careful remark on uniqueness. All were done.

## 3. Formal and computational evidence: pass

| Paper | Lean, namespace `PowerMeanStability` |
| :--- | :--- |
| $\mathcal P$, $\int u\,\mathrm d\mu$, $K_p$, hypothesis of Theorem 2 | `Prob`, `integ`, `K`, `Approx` |
| Lemma 3 | `Approx.exists_limit` |
| Lemma 4 | `Limit.mix_le`, `Limit.mix_congr` |
| Lemma 5 | `Limit.continuousOn_mix` |
| Lemma 6 | `Limit.point_strict`, `L_mix_strictMono`, `exists_mix` |
| Proposition 7 | `exists_local`, `utility_unique`, `exists_utility` |
| Theorem 2 | `exists_exponent`, `Approx.close` |
| Quasi-arithmetic, $\varepsilon$-multiplicative and power means | `IsQuasiArithmetic`, `IsMultiplicative`, `powerMean` |
| Theorem 1 | `approx_of_unif`, `stability_of_power_means` |

- No mathematical premise is assumed. The remarks are not formalized.
- In Lean, finitely supported measures are elements of the group algebra of $(\mathbb R,+)$ over $\mathbb R$, and $\mathcal P$ is the convex hull of the point masses. The tuple `tupleMul x y` lists the products in another order than the source; quasi-arithmetic means are symmetric.
- A reviewer who did not write the Lean code compared the definitions and both theorems with the paper and the source. In a separate file the reviewer checked that the arithmetic mean satisfies the hypotheses, that `powerMean` gives the arithmetic mean for $p=1$ and the geometric mean of two numbers for $p=0$, and one value of `tupleMul`. No mismatch was found. The reviewer asked for one more exact docstring and one word in the README; both were done.
- The two modules were compiled locally with the pinned Lean 4.36.0 and Mathlib, and both theorems use only `propext`, `Classical.choice` and `Quot.sound`. The full build and the global audit are run by continuous integration (gate 5).
- [`scripts/check.py`](scripts/check.py) (standard library; under a second) ends with `all checks passed`. For a generator that oscillates around $e^t$ it tests the telescoping bound of Lemma 3 on random measures and their convolution powers, and it tests Lemma 4 for $K_1$. As a control, the error of additivity for the generator $t^3$ grows without bound. This is supporting evidence, not proof.

## 4. Manuscript and repository: pass

The PDF was built from the final source with Tectonic, without warnings or unresolved references, and all four pages were inspected. The statements in the abstract, theorems, README, results index and Lean files were compared, and links were checked. Apart from this directory, the change adds one import and two lines to `.github/axioms.lean` and one row to `RESULTS.md`.

## 5. Release: pass

Continuous integration passed on [the pull request](https://github.com/73is37backwards/loose-ends/pull/85) before merging: the full build (20039 jobs) completed, and the global audit reports only standard axioms for 437 of 437 listed theorems.

The 23 December audit checked the original 2008 report, p. 95: the definition explicitly assumes $\varepsilon>0$, although the subsequent question prints $\varepsilon\ge0$. The positive range is the literal domain of the reciprocal bounds. The source of the exact-additive representation used for context (Mu–Pomatto–Strack–Tamuz, 2024, Theorem 1) was also checked in the author version.
