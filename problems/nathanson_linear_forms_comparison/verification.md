# Verification

## Source fidelity and scope

- M. B. Nathanson, *Problems in additive number theory, I*, [arXiv:math/0604340v2](https://arxiv.org/abs/math/0604340v2), Problem 8, p. 5 (2006), raises the directed comparison.
- M. B. Nathanson, K. O'Bryant, B. Orosz, I. Ruzsa, and M. Silva, *Binary linear forms over finite sets of integers*, Acta Arithmetica 129 (2007), 341–361, [arXiv:math/0701001](https://arxiv.org/abs/math/0701001), Problem 3, p. 2 and Theorem 1, pp. 2–3, formulate the broader comparison and provide amplification. Their binary case is already known.
- M. B. Nathanson, *Problems in additive number theory, III*, [arXiv:0807.2073v1](https://arxiv.org/abs/0807.2073v1), Problem 9, p. 6 (2008), asks the precise directed question for same arity $h\ge3$, nonzero integer coefficients, gcd one for both lists, and neither a permutation nor global negation.
- G. Iyer, O. Lazarev, S. J. Miller, and L. Zhang, *Generalized more sums than differences sets*, J. Number Theory (2012), [arXiv:1108.4500](https://arxiv.org/abs/1108.4500), Theorem 2.2, gives the sign-only case for equal total arity.
- M. B. Nathanson, *Comparison estimates for linear forms in additive number theory*, J. Number Theory 184 (2018), 1–26, [DOI](https://doi.org/10.1016/j.jnt.2017.08.006), gives related modular comparisons under additional subset-sum assumptions.
- R. Jeong and S. J. Miller, *Phase transitions for sparse random sets under linear forms*, [arXiv:2309.01801v3](https://arxiv.org/abs/2309.01801v3) (2026), Section 1.1, establishes the related random image threshold; it does not give the present simultaneous full-image/omitted-residue construction.

The proof addresses the directed comparison completely under the literal 2008 hypotheses, and proves both strict directions. The broader equal-cardinality condition of the 2007 Problem 3 remains outside scope. It uses no premise of generic coefficient distinctness, absence of repeated coefficients, or absence of vanishing subset sums. All choices of variables allow repetition; repeated-coordinate representations of the forbidden residue are separately excluded.

## Proof structure and Lean crosswalk

The development proves the modular existence theorem then lifts it to positive integers.

- `Rank.lean`, `Pattern.lean`, `PatternCount.lean`: disjoint matching row independence, basis extension, rank deficit for touching nonproportional rows, injective incidence encoding, and affine realization counts.
- `FieldCount.lean`, `Overlap.lean`: nonzero coefficient rows and cross determinants survive reduction; affine fiber bounds, overlapping-support pair count, repeated/forbidden coordinate count, and unordered support count.
- `Probability.lean`: exact finite uniform product probability, independent rounds and vertices, first/second moment formulas, inclusion bounds, and union bound.
- `BadPattern.lean`, `Repeated.lean`, `Coverage.lean`: probability estimates for each incidence and repetition pattern, extraction of abstract patterns from actual witnesses, and uniform cover avoidance.
- `Deletion.lean`, `Extraction.lean`, `GoodUnionAlt.lean`, `FiniteLocal.lean`: matching from avoiding sets, simultaneous good outcome, and deterministic deletion preserving every desired residue while excluding the forbidden one.
- `Moments.lean`, `LocalNumerics.lean`, `BudgetAsymptotic.lean`: deterministic moment and probability budget inequalities for sufficiently large field cardinalities. The sampling parameters are exactly $m=\lfloor p^{1/h}\rfloor$, $t=\lfloor p^{1/(32h^2)}\rfloor$, $q=m/p$, $L=t$.
- `CRTCore.lean`, `CRTPrime.lean`, `CRT.lean`: coprime modulus product, convergence of prime reciprocal products (using Mathlib's standard result), residue-image and positive representative lift.
- `Normalized.lean`: gcd-one hypothesis excludes rational proportionality except global signs, up to permutation.
- `LocalCore.lean`, `Main.lean`: exact modular and integer endpoints with no extra assumptions beyond their stated nonzero/inequivalence hypotheses.

The probabilistic proof uses finite probability spaces, not a random search. In particular it does not assume independence of overlapping representation-support events. The estimate for their second moment counts all actual overlaps. All numerical thresholds are uniform in the residue and allowed finite hitting sets. The proof does not depend on a computationally sampled instance.

## Priority screen

Search performed on 22 December 2026 using original titles and identifiers, the directed comparative theory, generalized MSTD, comparisons of integer linear form images, finite field and random modular comparison terms; checked indexed web, arXiv, external AI research registries and fork-/PR-inclusive GitHub searches. The sources listed above were inspected for exact scope. No matching general resolution with arbitrary nonzero integer coefficients was located. This is a bounded search rather than a proof that no private or unindexed result exists.


## Final build

All 22 repository-qualified Lean modules were compiled locally against Lean
4.36 and Mathlib v4.36.0 with `-DwarningAsError=true`, exit 0. Every module
uses the repository conventions `module`, `public import` and
`@[expose] public section`, in the single namespace `NathansonComparison`.
The four headline declarations are:

- `NathansonComparison.prime_witnesses`
- `NathansonComparison.nathanson_directed_comparison`
- `NathansonComparison.nathanson_problem9_normalized`
- `NathansonComparison.nathanson_both_directions`

Each depends exactly on `propext`, `Classical.choice`, and `Quot.sound`.
No custom axioms, placeholders, or additional theorem premises are used.
The normalized endpoint expresses gcd one on both absolute coefficient
lists, nonzero coefficients, no matching permutation nor global negation,
and strict image-cardinality comparison on a finite set of positive
integers. The modular endpoint quantifies over every sufficiently large
prime, not a subsequence.

The four-page PDF was compiled from the exact included source using Tectonic,
twice after the last source change. No unresolved references or layout
warnings were reported. All four pages were rendered and visually inspected.
The source and PDF in the release were byte-compared against the final
working copies.

SHA-256:
- `paper.tex`: `6b15fd77a8cd00830e4367bebc0d1a46d6c66580c6be6bcdacb3aef628b2da84`
- `paper.pdf`: `ee4767c76a58ae0e54bcf5460e84f511002f912be0322230687541faca5cee03`
