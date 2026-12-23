# Source and priority check · 23–24 December 2026

**Original.** Emanuel Carneiro, Renan Finder and Mateus Sousa, *On the variation of maximal operators of convolution type II*, [arXiv:1512.02715v1](https://arxiv.org/abs/1512.02715v1), 9 December 2015; [Rev. Mat. Iberoam. 34 (2018), 739–766](https://doi.org/10.4171/RMI/1002). In the [publisher's PDF](https://ems.press/content/serial-article-files/38702), equation (1.2) on p. 740 is the one-dimensional TV inequality; §1.2 p. 741 explicitly gives the stable multiplier exp(−t(2π|ξ|)^α), 1≤α≤2, and states that variation diminution for it was open. The next displayed family (1.5) solved in that paper has a different Fourier symbol. The new result here is the one-dimensional TV case for every interior exponent, not their complete higher-dimensional program.

**Known endpoints.** [Carneiro–Svaiter, JFA 2013](https://doi.org/10.1016/j.jfa.2013.05.012) proves variation diminution for Gaussian heat α=2 and Poisson α=1 averages. Those exponents are credited, not rediscovered.

**Nearest later results checked.** [González-Riquelme, arXiv:2105.15020](https://arxiv.org/abs/2105.15020) studies ordinary heat, Poisson, and a fractional Poisson kernel of the form (1+|x|²)^−s arising from a weighted elliptic extension. The latter is not the intermediate stable heat density. Bortz–Egert–Saari's work uses divergence-form elliptic and parabolic energy flows, not the intervening stable multiplier. Chen et al., [Potential Analysis 2026](https://doi.org/10.1007/s11118-025-10275-4), studies an uncentred interval operator weighted by a function of its length, not these centred convolution kernels. [Carneiro–Weigt, arXiv:2610.18544v1](https://arxiv.org/abs/2610.18544) formulates a broader kernel conjecture and does not prove or disprove the stable subfamily. [Okidoki9903/unsolved-science PR 3604](https://github.com/Okidoki9903/unsolved-science/pull/3604) treats resolvent kernels and nonmonotone examples; it does not establish the theorem here.

**Search scope.** Title, authors, exact multiplier and question, fractional heat versus fractional Poisson kernels, stable maximal semigroups, variation diminishing, subharmonicity on the detachment set, Marchaud derivatives and forward-time curvature. Checked open-access papers and CFS citing works via OpenAlex, arXiv, web and GitHub code/issue/PR searches; checked author/problem aliases in the following high-volume repositories:

- the-omega-institute/trureturing
- lefttosolve2/open-math-agents
- google-deepmind/formal-conjectures
- openai/math
- LuminaBench/solved-conjectures
- 1337isnot1337/solved-conjectures
- DannyExperiments/Resolved-Open-Problems
- kolinhuang0427/open-math-results
- frenzymath/Rethlas_results
- MColbrook/AIM
- 73is37backwards/loose-ends
- Okidoki9903/unsolved-science

No earlier proof of the quoted one-dimensional intermediate stable-semigroup inequality was found in the sources checked. This is a bounded search, not an absolute guarantee of priority. A specialist literature review would still be valuable before external journal submission.

**Final reproducible GitHub queries (UTC 23 December night / 24 December CET).** The four default-branch code queries across the 12 repositories above were: `1512.02715` (0), `"Carneiro" "Finder"` (0), `"fractional heat" "variation"` (0), `"stable semigroup" "variation"` (1 unrelated linear-stability file in an openai/math Schrödinger manuscript). Global pull-request exact identifier: 0. Global stable-semigroup/variation: one unrelated [delayed neural fields PR](https://github.com/facebookresearch/atlas-lean/pull/43582). Fractional-heat/variation also returned e.g. [Dirichlet heat content](https://github.com/facebookresearch/atlas-lean/pull/49738), [Bohr no-go](https://github.com/GettysburgResearch/riemann/pull/618) and unrelated results; none verified as a proof of the stable maximal inequality. Default-branch code indexing does not cover private, unindexed or non-default-branch files; the citation graph and direct DOI full text are not exhaustive. Publisher originals were used for the CFS and Carneiro–Svaiter statements. The DOI landing page for Chen was not available via the browser search; the author's university repository abstract identifies its uncentred operator.

**Classical input.** [John P. Nolan, author's stable-law chapter](https://edspace.american.edu/jpnolan/wp-content/uploads/sites/1720/2020/09/Chap1.pdf), Definition 1.6 and formula (1.2) give the symmetric stable characteristic function at all allowed exponents; Theorem 1.9 gives a smooth density. Scaling by t^(1/α) yields the exact symbol in this note. Existence of these well-known laws is distinguished from the newly verified implication from the exact symbol to variation contraction.

**Additional index screen.** Focused queries against Palomar, ProofXiv, aiXiv, Is It Solved, Conjectures.io, Hexagon, Clopen, UnsolvedMath, Open Proof Network, Trough, House of Vibe Research, Evidence Press, Mathematics Distributed Systems, Orchard Math, AI Proof Watch, MathOverflow and Zenodo using the exact paper identifier, stable maximal operators and variation returned no relevant matching resolution. Unindexed work remains a limitation.

## Mathematical and formal review

The proof was reconstructed independently from the original question: the positive compensated scalar remainder, the absolutely integrable product of the time-frequency integrands, Fourier inversion of the stable density, differentiation bounds, a positive-time maximizing profile and the constant infinite-time limit, concave-contact exclusion, whole/half-line envelope maximum principles, compression to alternating partition extrema, finite-step approximation preserving variation, positive averaging and uniform perturbation. Endpoint and sign conventions were independently checked. In particular, the signed-input argument is applied to the absolute value only at the end; the ordinary supremum over all positive real times is used, not a finite or rational time mesh.

Lean 4.36.0 (611c117bfa7b7ae1cfcf246ce6fba31e8f509e9), Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842. Clean builds from sources in two separate layouts passed, including all 17 repository modules with `warningAsError`. The main declaration is `StableMaximal.stable_maximal_variation`; it takes any exponent strictly between 1 and 2, any family whose kernels satisfy `IsStableDensity` (continuous nonnegative integrable density of mass one and the literal complex Fourier symbol), and any real function of bounded variation. Its conclusion uses actual ordinary convolution, supremum over all real positive times and Mathlib's `eVariationOn`. The theorem does not assume the curvature identity, derivative bounds, continuity of the envelope, attainment of a time optimum, or a step-function input. The only cited classical input is existence of the stated probability densities; the endpoints are separately known. Ten named headline/bridge declarations in the repository axiom audit use only `propext`, `Classical.choice`, and `Quot.sound`. No holes or custom axioms.

## Independent checks

From the repository root, run `python3 -O -W error problems/stable_maximal_variation/scripts/verify.py` and `python3 -O -W error problems/stable_maximal_variation/scripts/check.py` (SciPy 1.17.0, NumPy). The first checks 72 Fourier CDF values against independently implemented stable-law CDFs (maximum error 5.11e-15), 30 compensated multiplier rescalings (worst relative error 2.14e-12), six temporal maxima with wrong-sign controls, and 12,288 exact rational variation-bin cases. The separate script directly integrates the compensated future-time expression against the SciPy CDF (including the singular near-time limit and analytic linear tail). All six cases pass, maximum absolute error 2.01e-8, and all six sign-reversed targets are rejected. Numerical checks corroborate, not replace, the formal proof.

## Presentation and release

Final three-page manuscript includes the original question, independent antecedents, the finite alternating-peak partition proof used by Lean and the precise AI disclosure. TeX compiled twice, no warnings or overflow, all pages inspected. No peer review or absolute novelty claim. Repository CI on the exact PR head must pass before merge.
