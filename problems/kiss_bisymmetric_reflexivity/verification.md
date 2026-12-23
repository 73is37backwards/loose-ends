# Verification record

## 1. Question and priority: pass

- **Source.** Questions 6.4, 6.5 and 6.6 of G. Kiss, [arXiv:2601.16247v3](https://arxiv.org/abs/2601.16247v3) (1 November 2026), pp. 17–18. There, $I$ is an interval with nonempty interior, and Questions 6.4 and 6.5 assume that $F$ is bisymmetric, symmetric and strictly increasing in each variable. Question 6.5 asks about one nondegenerate subinterval $J\subset I$. These are the hypotheses used here.
- **Scope.** Questions 6.4 and 6.5 are answered for each interval $I$: positively if and only if $I$ is compact. Question 6.6 asks for existence, and whether one interior reflexive point forces any local continuity. It is answered by one associative operation on $\mathbb R$. We do not decide for which other intervals such an example exists.
- **Closest work.** Theorem 5.1 and Remark 3.9 of the source; Burai, Kiss and Szokol (2021); Kiss and Okamura, [arXiv:2611.23300](https://arxiv.org/abs/2611.23300), who answer Question 6.3. The full texts of [arXiv:2611.23300](https://arxiv.org/abs/2611.23300), [arXiv:2611.10021](https://arxiv.org/abs/2611.10021) and [arXiv:2606.05221](https://arxiv.org/abs/2606.05221) were searched for these questions. They were also searched for on arXiv, OpenAlex, GitHub and the web, last on 23 December 2026. No earlier answer was found, which is not a guarantee of priority.

## 2. Mathematics: pass

A reviewer who did not develop the argument compared the questions with the source and checked every proof from the paper. The reviewer found no error or gap, and asked for more precise wording: which kinds of continuity fail at one reflexive point, that $L$ and $R$ belong to $I$ in Step 4, and a clearer notation in the proof of Theorem 3. All of this was done. The discontinuity at $(0,0)$, noticed by the reviewer, was added to Theorem 3 and to the Lean file.

## 3. Formal and computational evidence: pass

| Paper | Lean (`BisymmetricReflexivity`) |
| :--- | :--- |
| Lemma 4 | `IsBisym.diffLE_of_le`, `IsBisym.diffLE_trans`, `IsBisym.diffLE_map` |
| Lemma 5 | `IsBisym.no_infinitesimal` |
| Theorem 1 | `reflexive_and_continuous_of_isCompact` |
| Theorem 2 | `exists_of_not_isCompact` |
| Properties of formula (1) | `floorOp_spec` |
| Question 6.4, Question 6.5 | `continuous_iff_isCompact`, `reflexive_iff_isCompact` |
| Theorem 3 | `exists_associative_one_point_reflexive` |

- No external premise is used. The last sentence of Theorem 1 (Aczél's theorem), the last remark, and the comment that $F$ has some points of continuity are not formalized.
- Another reviewer, who did not write the Lean code, stated Questions 6.4 and 6.5 independently, without the structure `IsBisym`, and derived the answers for $[0,1]$, $[0,1)$ and $\mathbb R$. The reviewer found no mismatch in the theorems, and asked to state the properties of formula (1) and Theorem 2 as separate theorems. Both were added.
- The new modules were compiled locally with the pinned Lean 4.36.0 and Mathlib, without warnings, and the headline theorems use only `propext`, `Classical.choice` and `Quot.sound`. The full build and the global audit were run by continuous integration (gate 5).
- [`scripts/check.py`](scripts/check.py) (standard library only; a few seconds) ends with `all checks passed`. With exact fractions it tests bisymmetry, symmetry, monotonicity and the reflexive points of both examples, associativity of the second, and its jumps. As a control, an operation that averages instead of adding digits is rejected. This is supporting evidence, not proof.

## 4. Manuscript and repository: pass

The PDF was built from the final source with Tectonic, without warnings or unresolved references, and every page was inspected. The statements in the abstract, theorems, README, results index and Lean files were compared, and links were checked. Apart from this directory, the change adds one import and six lines to `.github/axioms.lean` and one row to `RESULTS.md`.

## 5. Release: pass

Continuous integration passed on [the pull request](https://github.com/73is37backwards/loose-ends/pull/83) before merging: the full build (20033 jobs) completed, and the global audit reports only standard axioms for 434 of 434 listed theorems.
