# Verification

References to this result's paper (its sections, lemmas and theorem numbers) are to the archived version: [paper.pdf](https://github.com/73is37backwards/loose-ends/blob/fe60fc6a7b565488b662e4ff084632d71a43ce5a/problems/pales_monotone_stability/paper.pdf).

Record for the [release gate](../../REVIEW.md).

## 1. Question and priority

**Correction, 26 December 2026.** The search described below missed an earlier result: Kravatskiy had answered the 2019 question some hours earlier. The [problem page](README.md#prior-work) gives the reference and says what is left as new.

| Source statement (Páles, [Ann. Math. Sil. 33 (2019)](https://doi.org/10.2478/amsil-2019-0002), pp. 319–321) | Result here |
| :--- | :--- |
| $D\subseteq\mathbb R^n$ open and convex; is there $c_n\ge0$ such that every $\varepsilon$-nondecreasing $p:D\to\mathbb R^n$ has a nondecreasing $q:D\to\mathbb R^n$ with $\lVert p-q\rVert\le c_n\varepsilon$ on $D$? | No, for every $n\ge2$ and every nonempty open convex $D$: Theorem 1 and Corollary 2 |
| The case $n=1$, with $c_1=1/2$ | Known, quoted |
| Páles, [General Inequalities 8, Problem 3.1](https://ftp.gwdg.de/pub/misc/EMIS/journals/JIPAM/images/GI8/Art49_v4n3_GI8.pdf), September 2002 (published 2003), pp. 15–16: is every approximately convex function a sum of a convex function, a bounded function with norm at most $c_n$ times the additive error, and a Lipschitz function with constant at most $d_n$ times the distance-dependent error? | No; set the additive error to zero and the distance-dependent coefficient positive. Theorem 1(ii) refutes the proposed decomposition on every nonempty open convex set and Theorem 3 rules out even arbitrary bounded errors on the whole space. |

The definition of $\varepsilon$-nondecreasing maps is that of the source. The statements on functions (Theorem 1 (ii) and Theorem 3) are not asked in the 2019 source, but directly refute the earlier Problem 3.1. They concern the class of Jofré, Luc and Théra and the decomposition proved by Páles in 2003 for one variable.

The searches were made on 22 and 23 December 2026 and repeated against the final statements. They covered the web, arXiv, OpenAlex, GitHub issues, public collections of solved problems, and the lists of works that cite Páles (2003) and Jofré–Luc–Théra (1998). OpenAlex lists no work that cites the source. No earlier answer was found. The 23 December independent audit checked both original problem statements. It identified the 2002 question and its exact connection to the already formalized function result; searches for the decomposition problem did not find an earlier resolution. The chapter of Luc, Ngai and Théra (1999) and the full texts of Páles (2003) and Ngai–Penot (2007) were not available; for these, abstracts and quotations in other papers were used. This is not a guarantee of priority.

## 2. Mathematics: pass

A reviewer who did not develop the argument reconstructed every lemma and both theorems from the manuscript, including $N=2,3$, sets $D$ that are not convex, and heights with finite and infinite supremum. No error was found. With independent code the reviewer computed the exact distance from the block to monotone data for seven values of $N\le200$ by linear programming; it exceeds the bound of Lemma 6 in each case. The reviewer also tested inequality (4) on three glued examples. The reviewer asked for a more careful last sentence in the abstract, a proof of Corollary 2, a precise Remark 9, separate notation for the error constant in Lemma 7, one more reference, and a real test of Lemma 8 in the script. All were done.

## 3. Formal and computational evidence: pass

| Paper | Lean, namespace `MonotoneStability` |
| :--- | :--- |
| Conditions (1), (2), (3) and the two implications | `EpsMonotoneOn`, `MonoOn`, `EpsConvexOn`, `ApproxSub`, `ApproxSub.epsMonotoneOn`, `ApproxSub.epsConvexOn` |
| Lemmas 4 and 5 | `entropy_le`, `data`, `exists_block` |
| Lemmas 6 and 7 | `log_le_of_monotone`, `log_le_of_convex` |
| Lemma 8 | `glue` |
| Theorem 1 | `exists_unstable` |
| Corollary 2 | `not_stable` |
| Theorem 3 | `exists_not_convex_add_lipschitz_add_bounded` |

- No mathematical premise is assumed. Remark 9 is not formalized; it follows from `ApproxSub`.
- In Lean, maps on $D$ are maps on the whole space whose properties are required only on $D$.
- A reviewer who did not write the Lean code compared the definitions and the three theorems with the paper and the source. With one test file the reviewer checked that the hypotheses can be satisfied, that the version for maps defined only on $D$ follows, that clause (ii) agrees with Mathlib's `LipschitzOnWith`, and that the hypothesis on the dimension cannot be dropped. No mismatch was found. The reviewer asked for more exact wording here, in the README and in the script. All was done.
- The two modules were compiled locally with the pinned Lean 4.36.0 and Mathlib, and the three theorems use only `propext`, `Classical.choice` and `Quot.sound`. The full build and the global audit were run by continuous integration.
- [`scripts/check.py`](scripts/check.py) (numpy; about a second) ends with `all checks passed`. It tests Lemma 4, the values $P(x_k)=v_k$ in Lemma 5, the sum in Lemma 6, and which block attains the maximum in Lemma 8 for two blocks. As a control, the inequality at the points $x_k$ fails when the drift in the normal direction is removed. Lemma 7 is not tested by the script. This is supporting evidence, not proof.

## 4. Continuous integration: pass

Continuous integration passed on [the pull request](https://github.com/73is37backwards/loose-ends/pull/79) before merging: the full build (20021 jobs) completed, and the global audit reports only standard axioms for 425 of 425 listed theorems.
