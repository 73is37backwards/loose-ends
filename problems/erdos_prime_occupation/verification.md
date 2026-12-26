# Verification record

References to this result's paper (its sections, lemmas and theorem numbers) are to the archived version: [paper.pdf](https://github.com/73is37backwards/loose-ends/blob/fe60fc6a7b565488b662e4ff084632d71a43ce5a/problems/erdos_prime_occupation/paper.pdf).

## 1. Question and priority: pass

The primary [Astérisque paper (1979), p. 77, eq. (4)](https://www.numdam.org/item/AST_1979__61__73_0.pdf), also available in the [author archive](https://www.renyi.hu/~p_erdos/1979-21.pdf), specifies the strict width-one interval and asks to calculate the count's distribution, noting its square-root scale. The earlier [Erdős paper (1969), p. 179](https://www.renyi.hu/~p_erdos/1969-07.pdf) studies a sign-count arcsine law, and Tenenbaum's 2013 survey discusses the different shrinking-window statements. Searches by title, original statistic, local-time terminology, rank occupation and half-normal law did not identify an earlier solution of this exact question. Priority remains provisional.

## 2. Mathematics: pass

An independent reviewer verified the literal statement against the original scan, and independently reconstructed the endpoint probability identity, reciprocal-prime mean and variance estimates, feasible local index range, uniform joint asymptotic and domination, central-weight convolution, negligible small-gap tuples, factorial moment identity, ordinary-moment limit, cosine-Taylor characteristic function argument, and Kubilius cutoff transfer. No unresolved mathematical objection remains.

The published inputs are precisely:

- Rosser–Schoenfeld (1962), (3.17) and (3.20), reciprocal-prime estimate, represented by `Occupancy.MertensRecipQuant`.
- [Auld–Neammanee (2024), Theorem 1.2](https://doi.org/10.1186/s13660-024-03143-z), explicit uniform Poisson-binomial local estimate with variance at least one, weakened to 5/V and represented as `AuldNeammaneeLocal`. Feasibility of the integer index is proved.
- [Ford, Anatomy of integers, Theorem 4.5, p. 48](https://ford126.web.illinois.edu/Anatomy_lectnotes.pdf), Kubilius total-variation bound for independent prime exponents; projection to prime presence is `KubiliusMaskTV`.

Neither the proposed distribution law nor a new mathematical lemma is assumed.

## 3. Formal and computational evidence: pass

The literal theorem `PrimeOccupation.erdos_prime_occupation_half_normal` proves `HalfNormalOccupationLaw`, the empirical threshold-count limit for every real threshold as the natural-number cutoff tends to infinity. The extension to real cutoffs is immediate by taking integer parts and is stated in the paper. Values at the finitely many small integers do not affect either limit. The displayed integral formula is the standard density formula for the absolute value of a standard normal; the formal endpoint uses the corresponding Gaussian measure. An independent statement-to-Lean reviewer verified the exact finite mask measure, rank, strict endpoints, normalization, all three external statements, and the natural cutoff.

| Manuscript | Lean |
| :--- | :--- |
| Literal prime rank, strict windows, model | Core, Cutoff |
| Joint event and independent block count identity | JointCore, JointProbability, JointSum |
| Uniform local estimates including endpoint and feasibility checks | LocalMean, WindowMean, RelativeNormal, JointLocal |
| Discrete convolution, small-gap estimate and relative transfer | Convolution, GapAsymptotic, SmallGaps, GapTransfer, JointGapTransfer, JointRankTransfer |
| Rank tuple bijection and factorial moments | OrderedTuples, ChooseMoment, GapRank, FactorialMoment |
| Ordinary moment convergence, cosine Taylor and normal law | OrdinaryMoment, CosineTaylor, CosineMoment, HalfNormalBridge, ModelMeasure, ModelMain |
| Literal integer transfer and assembly | NormalizedTruncation, ArithmeticCombined, Main |

The diagnostic `python3 scripts/check.py` reproduces 4,096 exact rational masks, 16 joint events, five choose-moment equalities and 40 even-convolution identities, and rejects an incorrect interval-rank variant. These are supplementary exact finite checks, not proof of convergence.

## 4. Repository build: pass

All 28 repository-qualified modules compile on Lean 4.36 with warnings treated as errors, and the headline and supporting declarations use only standard Lean axioms.

## 5. Repository-wide audit: pass

Repository-wide build and axiom audit passed on main commit [679ba29](https://github.com/73is37backwards/loose-ends/commit/679ba294a4f650b8e1d6599c70c024109874dbdb), [CI run 51320644930](https://github.com/73is37backwards/loose-ends/actions/runs/51320644930): 455/455 requested declarations used only standard axioms.
