# Verification record

## Scope and priority

- [Erdős and Tenenbaum, 1981](https://doi.org/10.5802/aif.815), p. 19, remark after Theorem 1, suggests a continuous increasing limiting distribution. [Erdős's 1981 survey](https://users.renyi.hu/~p_erdos/1981-13.pdf), p. 72, explicitly asks about the distribution with open dyadic bins. [Tenenbaum, 2013](https://tenenb.perso.math.cnrs.fr/PPP/Erdos-100.pdf), pp. 6–7, uses the opposite half-open convention and asks to determine all discontinuity points, if any, after equation (15); Theorem 1 resolves the upper endpoint.
- Hall–Tenenbaum, [*Divisors* (1988)](https://doi.org/10.1017/CBO9780511566004), Chapter 4, establishes the limiting law and the lower-tail estimate. [Uyar (2026)](https://aliuyar.dev/math/hall-tenenbaum-erdos-448-lean4/) formalizes existence at continuity points and the upper bound, not global continuity. The exact [accepted source](https://github.com/lefttosolve2/open-math-agents/blob/2eefaff2d7d5b6f94cfb45cd7b00525ccbf8adcb/proofs/Erdos448.erdos_448.variants.hall_tenenbaum_distribution.lean) contains the two smooth-part approximation theorems used here (blob `f05141b78d507b2f2c9568e787da096f332e5745`, lines 3465–3467 and 3777–3778); the [upper-bound proof](https://github.com/lefttosolve2/open-math-agents/pull/66392) uses the left-closed bin convention.
- Maier–Tenenbaum (1984, 2009) use related Fourier-energy and fresh-prime methods for divisor proximity/concentration. The present argument requires a fixed nonzero prescribed shift and a uniform positive probability of finding a shifted ratio using a fresh block after conditioning on the past.
- Searches of the original literature, recent preprints, problem registries and formalization repositories, accepted proofs and open/closed pull requests found no prior proof of global continuity. This is a bounded priority search, not an absolute guarantee. The assertion refuted under Erdős Problem 448 and the stronger issue of strict increase on the unit interval are not claimed here.

## Mathematical review

The complete argument was reconstructed by two independent reviewers. Checks covered the exact phase average, finite CRT law and dominated convergence, the quantitative reciprocal-prime theorem of Rosser–Schoenfeld (1962, p. 70, inequalities (3.17) and (3.20)), finite Fourier expansion and Fejér kernel, exponential lower-tail control, Abel summation and integrated energy, separated intervals for fresh pairs, uniform probability and iteration, conversion of witnesses into actual divisor pairs, strictness under all finite exponent modifications, the marked product-space antichain estimate, the zero atom bound, and all three endpoint conventions. The reviewers checked Uyar's literal collision and mixing declarations and the published historical statements. No unresolved mathematical objection remains.

## Formal verification

The headline theorem [`Occupancy.tenenbaum_occupancy_continuity_real`](lean/Main.lean) gives one continuous monotone CDF with limits zero and one and the natural density limit at every real threshold for all three endpoint conventions, with a real cutoff. The joint statement includes the exact positive-integer prefix membership; the literal geometric bin definitions are checked by `upperBins_mem`, `mem_lowerBins_literal`, and `openBins_mem`. The external upper bound for strict counts implies the non-strict version used by `SmallRatioBound`: replace the threshold ε by 2ε for small ε, increase the constant, and use the trivial bound of 1 for the remaining thresholds.

All 61 repository-qualified modules compile under Lean 4.36 with warnings treated as errors. The headline theorem and audited supporting declarations depend only on standard axioms (propext, Classical.choice, Quot.sound).

The three types of external inputs are explicit theorem premises: the quantitative reciprocal-prime estimate, Uyar's two smooth-part approximation estimates, and the published small-ratio estimate. They are mathematical results cited in the paper, not new axioms or unproved steps in the new continuity argument. The Uyar proof is cited, not recompiled as part of this repository; the statements and their ratio/phase definitions were checked against the exact published source.

| Manuscript | Lean |
| :--- | :--- |
| Section 2: interval geometry, divisibility monotonicity and phase identity | Geometry, Arithmetic, Monotonic, Phase, PhaseCrosswalk, UyarRatio, BinCrosswalk |
| Lemma 3: finite smooth-part law and limiting probabilistic model | SmoothLaw, Empirical, DiscreteLimit, LawTransfer, UyarBridge, PrefixModel, ModelLaw, PrimeEnumeration |
| Sections 3.1–3.2: Fourier energy and probability estimates | RatioSigns, FourierFactors, FourierGrid, FourierEnergy, FejerKernel, GridEnergy, Abel, Oscillatory, MertensCore, MertensTail, Chernoff, LogMass, PairEnergy, PrimeEnergy, GoodPast, RatioGoodPast |
| Section 3.3: fresh pairs and tail witnesses | Clipping, FreshCandidate, FreshPairs, FreshConditioning, FreshLocal, FreshStep, FreshEstimates, FreshSchedule, PrimeBits, PrimeTransfer, TailWitness, TailFinal, RatioDivisors, RatioWitness |
| Section 4: strictness persists in limit | Witness, LimitStrict, ExponentMonotonic, PrefixStrict |
| Section 5: marked antichain and positive atoms | Activation, ActivationCore, ActivationDivergence, Antichain, FairCell, FairAtom, CDFEndpoint |
| Section 6: endpoint changes | Convention, DivisorGrowth, OpenBins, Main |

## Independent finite checks

Run `python3 scripts/check.py` from this directory. The supplementary finite test checks exact rational synthetic phase averaging, width scaling, overlap and divisor monotonicity; finite product law and marked antichains; finite cosine expansions; and negative controls. All checks passed: 298 phase identities, 1,192 width comparisons, 894 monotonicity tests, 3,204 overlap tests, 2,310 prime configurations (32 masks and 10 pairs), and 160 finite Fourier-character checks. Antichain bounds and negative controls also passed. These are diagnostics, not the proof.

## Manuscript

The exact TeX source was compiled twice with Tectonic, with no unresolved reference or overflow warning. All nine rendered pages were visually inspected.

## Release gates

| Gate | Decision |
| :--- | :--- |
| Exact question and priority | PASS; original 1981 and 2013 formulations, current accepted external proofs, and final scope checked. |
| Mathematical challenge | PASS; independent full reconstructions and convention/constant checks described above. |
| Formal and computational evidence | PASS locally; all 61 qualified modules and 16 headline declarations checked, finite diagnostics and negative controls passed. |
| Manuscript and repository | PASS; both exact builds, all nine pages, source links, statement crosswalk, and release-only file list checked. |
| Release | Pass. Repository-wide build and axiom audit passed on main commit [679ba29](https://github.com/73is37backwards/loose-ends/commit/679ba294a4f650b8e1d6599c70c024109874dbdb), [CI run 51320644930](https://github.com/73is37backwards/loose-ends/actions/runs/51320644930): 455/455 requested declarations used only standard axioms. |
