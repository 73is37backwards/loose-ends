# Verification

## 0. Candidate filter — pass

This is not just an isolated counterexample to a universal assertion: it proves that expansion is open and dense in the full class of normalized nonnegative even nonincreasing kernels and gives quantitative balls of failure with a common explicit input. In the 2019 formulation asking which kernels have sharp constant one, it supplies a structural obstruction to contraction rather than a complete classification. The classical centred single-box problem remains open.

## 1. Source and priority — pass (bounded search)

The exact source is E. Carneiro and J. Weigt, *On the variation and asymptotics of maximal functions*, [arXiv:2610.18544v1](https://arxiv.org/html/2610.18544v1), submitted 13 October 2026, Conjecture 1.1 and equation (1.2). Theorem 1.2 proves the restriction to indicators; that is unaffected. Conjecture 1.3, which asks for a dimensional bound, is not refuted. The arXiv history displayed only v1 when checked on 23 December 2026.

The older [survey, Question 6](https://arxiv.org/abs/1912.04625), asks about finite bounds and identifies kernels admitting constant one. The heat and Poisson positive cases ([Carneiro–Svaiter 2013](https://doi.org/10.1016/j.jfa.2013.05.012)) are consistent with an exceptional closed set of contractive kernels. The closest earlier public contribution located was [s66lem's PR 3604](https://github.com/Okidoki9903/unsolved-science/pull/3604), 1 December 2026, commit f0c4814. Its own scope note explicitly distinguishes its counterexamples without radial monotonicity from the radial decreasing conjecture. Its positive resolvent examples are not disputed here.

23–24 December 2026: searched the paper identifier, title, both authors, real/one-dimensional maximal convolution, radial/even decreasing variation, mixed boxes, scale mixtures, generic failure/open dense/nowhere dense, maximal variation and German aliases. Screened web/arXiv, Zenodo, Hexagon, Is It Solved, Palomar, ProofXiv, aiXiv, Left to Solve, Conjectures.io and the other relevant registry indexes via focused queries. Direct GitHub identifier/code searches in TrureTuring, Left to Solve, Formal Conjectures, OpenAI Math, LuminaBench, Cinna Davis, DannyExperiments, Open Math Results, Rethlas, AIM and this repository returned no matching proof; global issue and PR searches returned the nonradial PR above as the relevant near miss. Search results are bounded by indexing and access; no absolute priority claim is made. Recheck before any external submission.

## 2. Mathematical review — pass

Reconstructed all-continuum breakpoint maxima independently, including endpoints, the strict seven-point certificate, and the half-open point convention. Checked the two-scale separation via epsilon thresholds rather than assuming optimizing radii exist; dominated convergence for actual Lebesgue integrals, normalization, shape preservation, L¹ stability, and the finite-tail estimate were separately proved and audited. An independent reviewer reconstructed the open/dense argument, including the pedestal height, signed partition score, strict margin and tail passage, and verified the exponent and constant of the quantitative holes. No human peer review is claimed.

## 3. Formal and computational verification — pass

Built all 13 problem modules from source under Lean 4.36.0 (611c117bfa7b7ae1cfcf246ce6fba31e8f509e9) with mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842, `warningAsError` enabled. The literal headline theorems are:

- `KernelInstability.carneiro_weigt_refutation`: actual normalized radial probability density, real bounded-variation input, strict increase under the Lebesgue convolution supremum over all positive real scales.
- `KernelInstability.generic_noncontraction`: openness and density in relative L¹ balls for arbitrary real BV inputs; the signed bridge establishes equivalence with nonnegative measurable witnesses.
- `KernelInstability.TwoWall.quadratic_holes`: for every radial kernel and 0<η≤1, a radial mixture within distance 2η and an entire ball of radius η²/10000 whose members increase variation on the same explicit padded input.
- `KernelInstability.TwoWall.input_variation_eq`, `F_variation_eq` give the exact input variations 3 and 3+2B.

The public audit lists 25 declarations, including the exact integral, dilation, supremum, tail, signed-input and finite-partition bridges. Each prints exactly the standard axioms `propext`, `Classical.choice`, `Quot.sound`. No external mathematical premises, proof holes, native decisions or custom axioms. Theorems in the paper are end-to-end checked; the private exploratory arbitrary-scale and smooth-kernel follow-ups are not included.

Run `python3 -O -W error problems/maximal_kernel_instability/scripts/check.py` from the repository root. Independent rational evaluation of all radius breakpoints gives the L=12 maxima 1, 589/1152, 329/624, 589/1152, 1, and finite tail values 329/481248. The seven-point excess is 49931/6256224; the limiting tail bound gives 35/3744. All 87 widths L=7,7.5,…,50 and pure-box negative controls pass. These computations cross-check, but do not replace, the Lean proof.

## 4. Presentation and repository — pass

Manuscript aligned with the verified L=12 witness and exact half-open conventions, generic theorem and quadratic-hole statement. PDF generated from final TeX twice, no warnings or overflow, all three pages visually inspected independently. Citations, scope and links checked. No human authorship or novelty beyond bounded screening claimed.

## 5. Release

Local clean build and 25-declaration axiom audit passed. The PR's exact head must pass repository CI before merge.
