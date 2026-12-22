# Verification

## Scope

The result establishes an asymptotic property asked for by Almeida Filho–Bernardini, Question 6.3, rather than a solution of their independent Questions 6.1 and 6.2. The exact target is the diagonal count in OEIS A348619. The manuscript proves a quantitative error estimate for every nonnegative integer index, identifies the exact dominant subclass, and determines both empirical ratio limits in the original paper's Table 4.

## Literature and priority gate

- Primary source: G. B. Almeida Filho and M. Bernardini, *On pure κ-sparse gapsets*, Semigroup Forum **104** (2022), 213–227, DOI [10.1007/s00233-022-10254-w](https://doi.org/10.1007/s00233-022-10254-w). The paper appeared as [arXiv:2106.13296v3](https://arxiv.org/abs/2106.13296v3), dated 22 January 2022 (first version 24 June 2021). The exact question is Q6.3, preprint p.16; published stabilization theorem is Theorem 5.1, preprint p.12.
- [OEIS A348619](https://oeis.org/A348619) (internal revision 6 August 2024) lists the ten values through index 9, with no asymptotic formula. The two references are the original article and the later [A certain sequence on pure κ-sparse gapsets](https://arxiv.org/abs/2407.21563) (2024). The latter treats the different neighbouring diagonal A374773; its Question 6.3 is not A348619. The 2026 ordinarization article cites the refined monotonicity questions, not this asymptotic result.
- Search checked 22 December 2026: exact sequence number, article title, authors, `Question 6.3`, sparse gapset exponential growth, Pell, silver ratio, arXiv, ProofXiv, Left to Solve, Palomar, and GitHub. Global GitHub PR queries (all states) for `A348619` and `pure gapsets` had no matches; fork-inclusive repository search for `gapset` found one unrelated project. Direct ProofXiv search `papers?q=gapset` reported zero papers. A direct Palomar query returned no indexed sequence hit; its full dynamic search was not independently verified. The guessed Left to Solve and Delphi query URLs returned 404 and are not counted as successful checks; exact scoped web searches on those domains returned no hit. No matching prior asymptotic or exact dominant enumeration was located. This is a documented priority screen, not proof that no private or unindexed result exists.

## Formal verification

The published Theorem 5.1 is an explicit theorem argument, `stableGapsetTheorem`, not a new axiom. Lean verifies the entire new deduction, including the inverse structural correspondence from gapsets to offset configurations, weighted matching constraint, finite error bounds, exact dominant enumeration through formal power series, and both limiting ratios. Definitions agree with the source conventions for genera zero and one. All four final declaration names are `GapsetGrowth.gapset_growth_error`, `GapsetGrowth.gapset_growth_limit`, `GapsetGrowth.gapset_growth_ratio`, and `GapsetGrowth.gapset_growth_cumulative_ratio` in `lean/Main.lean`. In the independent source build, Lean 4.36 with Mathlib v4.36.0 and `-DwarningAsError=true` compiled all four, each depending only on `propext`, `Classical.choice`, and `Quot.sound`. Other audited central declarations include `card_diagonal_of_stable`, `singletonParams_card`, `other_card_bound`, and `cumulative_ratio_of_error`.

## Independent checks

- Mathematical audit: an independent agent checked the original stabilization statement, Frobenius bound, shift of the last maximal gap, both directions of the parameter correspondence, all counting weights, matching independence and selected matching size, rational error constants, and the two final limiting ratios. No defect found.
- `python scripts/check_counts.py 9`: exact parametrisation reproduces all ten OEIS values `1,2,5,12,30,70,167,395,936,2212`; independent numerical-semigroup tree generation through genus 15 reproduces the first six terms without the parameter classification.
- `python scripts/check_tail.py`: 5,550 exact anti-diagonal/greedy/rational envelope cases (`v≤150`, all `0<2e<v`), 56 exact assignment-factorisation cases (`r≤7`); a deliberately overlapping-block independence mutant is rejected.
- Numerical experiments are supplementary sanity checks; none is used as the proof of an infinite claim. Both scripts were rerun from the release tree and passed.
- The five-page PDF was regenerated from the final TeX source, with no LaTeX warnings. All pages were rendered and visually inspected. The exact source and PDF copies in the staging tree were byte-compared against their build originals.

## Release gate

PASS: all 25 repository-qualified `module`/`public import` Lean sources were built using the pinned Lean 4.36 and Mathlib v4.36.0, with `-DwarningAsError=true`. The four final declarations all report exactly `[propext, Classical.choice, Quot.sound]`. A source scan found no `sorry`, `admit`, `native_decide`, or `unsafe` declarations. The Lean parameter `H` stores magnitudes of negative offsets, matching the paper by changing their signs; the paper and Lean preserve the exact same count. The manuscript, source and scripts are included; compiled artifacts and drafts are excluded.

No claim of repository upload, merge, or CI success is made here; those are separate publication steps.
