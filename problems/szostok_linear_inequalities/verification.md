# Verification

References to this result's paper (its sections, lemmas and theorem numbers) are to the archived version: [paper.pdf](https://github.com/73is37backwards/loose-ends/blob/fe60fc6a7b565488b662e4ff084632d71a43ce5a/problems/szostok_linear_inequalities/paper.pdf).

Record for the [release gate](../../REVIEW.md).

## 1. Question and priority: pass

| Source statement (Szostok, [Ann. Math. Sil. 34 (2020)](https://doi.org/10.2478/amsil-2020-0007), pp. 301–302) | Result here |
| :--- | :--- |
| $a_i\in\mathbb R$, $\alpha_i\in[0,1]\cap\mathbb Q$; a continuous $f$ satisfies $\sum a_if(\alpha_ix+(1-\alpha_i)y)\ge0$ if and only if it is $k$-convex. Then $\Delta_h^{k+1}f(x)\ge0$ for $x,h\in\mathbb R$ | False for every odd $k$: Theorem 1. For even $k$ the hypothesis is never satisfied: Proposition 2 |

The source does not write "for every solution $f:\mathbb R\to\mathbb R$" in the conclusion, but the sentence before the conjecture asks for the solutions without the continuity assumption, so this is the meaning.

The searches were made on 23 December 2026: the web, arXiv, OpenAlex, public collections of solved problems on GitHub, the later papers of the author on the subject (2024 and 2025, doi 10.1007/s00025-023-02083-2 and 10.1007/s00010-025-01218-w), and the reports of the five later seminars of the same series (2022–2026). The two papers treat continuous solutions of the inequality and do not mention the conjecture. No earlier answer was found. A subsequent [proof of both parity conclusions](https://github.com/alexlegeartis/MathNotSlop/blob/57c0f93793a5b029ea0adff8e445756807186787/results/analysis/szostok-rational-inequality-counterexample/note.tex) appeared on 24 December 2026, after [the 23 December PR](https://github.com/73is37backwards/loose-ends/pull/81). This chronology is not a guarantee of priority.

## 2. Mathematics: pass

A reviewer who did not develop the argument reconstructed every step from the manuscript, including steps of both signs, $h=0$, the two cases of Lemma 5 and the two remarks, and found no error. With independent code and exact rational exponents the reviewer tested 25,000 rational pairs for each of $K=2,4,6$ and found no negative sum. The reviewer asked for more exact wording on the result of Bessenyei and Páles, on the range of $h$ and on what is left undetermined, and suggested a numerical example. All was done.

## 3. Formal and computational evidence: pass

| Paper | Lean, namespace `SzostokInequality` |
| :--- | :--- |
| Inequality (1), $k$-convexity | `Holds`, `KConvex` |
| Inequality (2) and identity (3) | `coeff`, `weight`, `sum_coeff`, `holds_iff` |
| Theorem 1 (i), (ii) | `continuous_solutions`, `exists_wild_solution` |
| Failure of the conjecture for odd $k$ | `szostok_conjecture_false` |
| Proposition 2 | `no_inequality_of_even` |
| The case $k=1$ | `six_point_inequality` |
| Lemmas 3–6 | `steep_mono`, `steep_add_le`, `le_steep_of_neg_one_le`, `wild_le`, `sum_wild_nonneg`, `exists_wild_diff_neg` |

- `KConvex` is the condition $\Delta_h^{k+1}f\ge0$ for $h\ge0$, which for continuous functions is equivalent to $k$-convexity (Kuczma, Chapter 15). The equivalence is not formalized in general; for $k=1$, `kConvex_one_iff` proves that it agrees with Mathlib's `ConvexOn`.
- The numerical example after the proof of Theorem 1 and the two remarks are not formalized.
- A reviewer who did not write the Lean code stated the conjecture independently and derived its negation for every odd $k$ from the theorems here, with the instances $k=1$ and $k=3$. The reviewer asked to allow real weights in Proposition 2, as in the paper, and to correct the name of the inequality for $k=1$, which has six points. Both were done, and the module was compiled again.
- The module was compiled locally with the pinned Lean 4.36.0 and Mathlib, without warnings, and the three headline theorems use only `propext`, `Classical.choice` and `Quot.sound`. The full build and the global audit were run by continuous integration.
- [`scripts/check.py`](scripts/check.py) (standard library only; a few seconds) ends with `all checks passed`. It tests the inequality at 40,000 random rational pairs for each of $K=2,4,6$ and the negative difference of Lemma 6. As a control, the same test finds negative sums for the coefficients of $(w-1)^K$. This is supporting evidence, not proof.

## 4. Continuous integration: pass

Continuous integration passed on [the pull request](https://github.com/73is37backwards/loose-ends/pull/81) before merging: the full build (20023 jobs) completed, and the global audit reports only standard axioms for 428 of 428 listed theorems.
