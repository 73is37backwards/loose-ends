# Verification record

## Scope and priority

[Tenenbaum's 2013 survey](https://tenenb.perso.math.cnrs.fr/PPP/Erdos-100.pdf), p. 7, equation (15), records the Hall–Tenenbaum bounds and poses question (i), improvement of those bounds. Here the lower bound is improved to $cz$ uniformly for every $0<z<1$. The upper bound and the asymptotic constant remain outside this result.

The closely related [continuity theorem](../tenenbaum_dyadic_occupancy_continuity/) establishes the exact geometric-prime model and all three equivalent endpoint conventions. The lower estimate in the model needs only that identification and the quantitative reciprocal Mertens estimate. [Hall–Tenenbaum (1988)](https://doi.org/10.1017/CBO9780511566004) is the original source for the older bounds. The author version of the 2013 survey states both bounds precisely. Independent English/French literature, registry and modern formalization searches found no equivalent linear improvement; the full relevant chapter of the 1988 book was not accessible, so absolute priority is not asserted.

## Mathematical review

Two independent auditors reconstructed the new proof, including tilted prime inclusion probabilities, finite-prefix likelihood ratios, uniform block means, moment and drift inequalities, the first-visit potential for arbitrary intervals, good stopping-crossing probability and control of the logarithmic product, disjoint prefix cells, and the conversion to the geometric-prime CDF. The reviewers verified the actual 2013 source and that no infinite likelihood ratio or unstated stopping assumption is needed. No unresolved mathematical objection remains.

## Formal verification

[Main.lean](lean/Main.lean) contains:
- Occupancy.occupancyLaw_linear_lower: for the geometric-prime limit law, there exists a positive absolute constant c such that $cz\le F(z)$ for every $0<z<1$. Its sole external mathematical premise is the quantitative Mertens estimate.
- Occupancy.tenenbaum_occupancy_linear_lower: one continuous monotone CDF with limits zero and one, all three literal real-cutoff arithmetic limits, and the uniform linear lower bound. External hypotheses are those already declared in the companion continuity proof (quantitative Mertens, Uyar's two fixed approximation estimates, and the Hall–Tenenbaum upper bound).

| Manuscript | Lean |
| :--- | :--- |
| Section 2: concrete tilted selection and likelihood | TiltBits, LowerMeans, LowerMGF, LowerBlocks, LowerLikelihood, LowerLikelihoodProduct |
| Lemma 1: block drift | LowerProb |
| Lemma 2: first-visit potential | LowerPotential, LowerIndependence, LowerConcretePotential |
| Lemma 3: controlled first crossing | LowerBad, LowerCrossing, LowerGood, LowerQ |
| Section 4: disjoint stopped-event comparison and CDF | LowerStopMasks, LowerMaskBridge, Main |

All 17 repository-qualified modules compile under Lean 4.36 with warnings treated as errors, and all audited declarations depend only on standard axioms (propext, Classical.choice, Quot.sound). Explicit previously established results are not re-proved.

## Independent finite checks

Run python3 scripts/check.py. Exact rational diagnostics verify 256 finite prime masks, the likelihood ratio and 109 stopped prefix cells (including exact partition and event-level probabilities), with a negative control for the reversed likelihood ratio. All tests passed. These checks are supplementary, not the proof.

## Manuscript and release gates

The exact TeX source was compiled twice with Tectonic, all four pages visually inspected and the references and links checked. No unresolved reference or layout warnings.

- Exact question and priority: PASS, with the scope and priority limitation above.
- Mathematical scrutiny: PASS; two independent full reconstructions.
- Formal and computational evidence: PASS locally; all proofs checked and diagnostics passed.
- Manuscript and repository: PASS.
- Release: pass. Repository-wide build and axiom audit passed on main commit [679ba29](https://github.com/73is37backwards/loose-ends/commit/679ba294a4f650b8e1d6599c70c024109874dbdb), [CI run 51320644930](https://github.com/73is37backwards/loose-ends/actions/runs/51320644930): 455/455 requested declarations used only standard axioms.
