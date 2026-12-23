# Verification

Record for the [release gate](../../REVIEW.md). Each gate is marked pass, not applicable or blocked.

## 1. Question and priority: pass

| Source statement (Páles, [Ann. Math. Sil. 27 (2013)](https://journals.us.edu.pl/index.php/AMSIL/article/view/14008), pp. 120–121) | Result here |
| :--- | :--- |
| $I$ an open interval, $f:I\to\mathbb R$; does finiteness of $V^{2,\mathbb Q}_{[a,b]}f$ for every $[a,b]\subseteq I$ imply $f=g-h$ with $g,h:I\to\mathbb R$ Jensen convex? | No, for every nonempty open $I$: Theorem 1 |
| The converse implication | Known, stated in the source |

The definitions of the $\mathbb Q$-partitions and of the variation are those of the source. The 23 December independent review checked the January report directly and found the same question repeated by Páles in the [May 2013 conference report](https://rep.up.krakow.pl/xmlui/bitstream/handle/11716/13665/af128--07--lesniak--piszczek--report-of-meeting-15-int-conf.pdf?isAllowed=y&sequence=1), Problem 4, p. 121.

The searches were made on 23 December 2026. They covered the web, arXiv, Crossref, Zenodo, GitHub code and issues, and the later reports of the same seminar. The closest papers found, by Olbryś ([2020](https://doi.org/10.2478/amsil-2020-0013)) and Ger ([2020](https://doi.org/10.2478/amsil-2020-0003)), treat other questions on delta-convex functions. Páles and Radácsi ([2018](https://arxiv.org/abs/1607.04026), Theorem 6) prove the corresponding necessary condition for functions convex with respect to a Chebyshev system, with a variation over all partitions, and leave its sufficiency open; Jensen convexity is not treated there. OpenAlex did not answer during the search. No earlier answer was found. This is not a guarantee of priority. The primary Riesz paper (Section II, pp. 34–36) proves the bounded slope variation/primitive of bounded variation equivalence; the Jordan decomposition yields the stated convex difference. Hartman (1959), Lemma 3, was also checked in the primary paper. Leiva et al. (2019), pp. 92, 94, document de la Vallée Poussin’s 1908 introduction of second variation; the historical 1908 paper and Veselý–Zajíček (1989) were not directly rechecked in full.

## 2. Mathematics: pass

A reviewer who did not develop the argument compared the paper with the source and reconstructed every lemma, the theorem and the remarks, including lines through the origin at irrational parameters, $B=0$, $D=0$, partitions with $n=1$, and the membership of all points in $I$. No error was found. With independent code the reviewer checked the formula of Lemma 3 and the value $2\varepsilon/(\varepsilon^2+4)$ exactly, and the bound of Lemma 4 numerically. The reviewer asked for narrower wording about two references, for $f$ to be introduced in Lemma 4, for a precise last remark, and for a mention of the axiom of choice. All were done.

## 3. Formal and computational evidence: pass

| Paper | Lean, namespace `JensenDifferences` |
| :--- | :--- |
| Definitions | `JensenConvexOn`, `IsRatPartition`, `slopeVariation`, `FiniteSecondRatVariation`, `F` |
| Lemma 3 | `F_line` |
| Lemma 4 | `finite_of_smooth` |
| Lemma 5 | `JensenConvexOn.exists_bound` |
| Theorem 1 | `exists_not_jensen_difference` |

- No mathematical premise is assumed. The remarks are not formalized.
- In Lean, functions on $I$ are functions on $\mathbb R$ whose properties are required only on $I$.
- A reviewer who did not write the Lean code compared the definitions and the theorem with the paper and the source. In a separate file the reviewer derived the negation of the implication for functions defined only on an interval $(c,d)$, with an independent definition of the variation, and checked that rational partitions exist and that `FiniteSecondRatVariation` fails for a discontinuous function. No mismatch was found. The reviewer asked for one more exact docstring; this was done.
- The module was compiled locally with the pinned Lean 4.36.0 and Mathlib, and the theorem uses only `propext`, `Classical.choice` and `Quot.sound`. The full build and the global audit are run by continuous integration (gate 5).
- [`scripts/check.py`](scripts/check.py) (standard library; under a second) ends with `all checks passed`. It tests the bound of Lemma 4 on random rational lines and partitions and, in exact arithmetic, the constant values $f(x+z_n)$. As a control, the same computation detects the infinite variation of $\lvert x\rvert^{1/2}$ across $0$. This is supporting evidence, not proof.

## 4. Manuscript and repository: pass

The PDF was built from the final source with Tectonic, without warnings or unresolved references, and all three pages were inspected. The statements in the abstract, theorem, README, results index and Lean file were compared, and links were checked. Apart from this directory, the change adds one import and one line to `.github/axioms.lean` and one row to `RESULTS.md`.

## 5. Release: pass

Continuous integration passed on [the pull request](https://github.com/73is37backwards/loose-ends/pull/84) before merging: the full build (20035 jobs) completed, and the global audit reports only standard axioms for 435 of 435 listed theorems.
