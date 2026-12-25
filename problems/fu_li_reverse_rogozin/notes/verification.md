# Reverse Rogozin: verification and priority record

Verification record, 25 December 2026. **Exact scalar i.i.d. result; sharp common-mode-quantile result; reduction, not a full answer, for the remaining arbitrary independent inputs.** No human mathematical review is asserted.

## Problem, scope, and primary sources

The original source is Zhen Fu and Jiange Li, *A reverse entropy power inequality for i.i.d. log-concave random variables*, arXiv:2510.09206v4 (9 November 2026), [HTML](https://arxiv.org/html/2510.09206v4), Theorem 1.2 and Remark 1.3, PDF p. 3. Theorem 1.2 compares the min-entropy `h∞ = -log ||f||∞` of the sum of two independent real log-concave variables to that of independent exponential variables whose respective min-entropies match the inputs. The direction is `h∞(X+Y) ≤ h∞(Z+W)`, or equivalently `||f_(X+Y)||∞ ≥ ||f_(Z+W)||∞`. Remark 1.3 poses the same comparison beyond two summands and in higher dimensions. Neither i.i.d. nor a common peak nor a common mode quantile is imposed in the original problem.

The manuscript proves the following deliberately differentiated statements:

- **Complete, sharp i.i.d. theorem:** all real log-concave probability densities, all integers `n ≥ 1`, including densities with no attained pointwise mode. `||f^{*n}||∞ ≥ ||f||∞ (n−1)^{n−1} exp(−(n−1))/(n−1)!`, with factor 1 at n=1. Every positive input peak occurs among exponential witnesses attaining the bound.
- **Complete, sharp common-mode-quantile theorem:** all finite independent lists of length ≥2 of mode-attaining real log-concave densities with arbitrary positive peaks and a common probability mass to the left of the chosen modes. Their sum has peak at least that of the exponential sum matched to all individual peaks. This includes arbitrary positive-weight sums of copies of a mode-attaining input. Exponential inputs themselves give equality.
- **General reduction:** without a common mode quantile, still for mode-attaining scalar inputs, the peak dominates the sum of matched asymmetric-Laplace references. The asymmetry parameters may differ. The final exponential comparison for such differing parameters is **not proved** here. No claim is made for multidimensional inputs, Shannon entropy, other Rényi orders, or uniqueness of extremizers.

## Prior work and priority audit

The following primary works were checked, not inferred from generic title matching:

1. Fu–Li v4, above: exact source theorem and remark (HTML lines 56–68 as retrieved), including the scalar, independent and matched-peak hypotheses. Lemma 3.8 treats the exponential comparison by change of measure for two monotone densities. Their prior two-input theorem is not a new contribution of this manuscript.
2. Fu and Li, *Rényi entropy increments of weighted log-concave sums and differences*, [arXiv:2612.29233v1](https://arxiv.org/html/2612.29233v1), 17 December 2026: §§2–3 treat weighted sums of two vectors and functional-to-geometric estimates, §3.1 explicitly cites the earlier scalar two-summand comparison, and §5 handles weighted differences of different densities with a mismatch correction. Neither the sharp all-n scalar gamma bound nor the independently scaled common-mode-quantile statement appears in the results examined.
3. B.-X. Han, G. Zhan, C. Zhou and Z.-N. Zhu, *Sharp Rogers–Shephard inequalities for Rényi entropy*, [arXiv:2610.15716v1](https://arxiv.org/html/2610.15716v1), 11 October 2026, Theorem 3 and Proposition 14: the signed-copy estimate `h_p(aX−bX′)≤h_p(X)+d log(a+b)` for all p≥1 is established in a stronger form than needed here. Our complementary-barycentre argument is an elementary scalar proof of its p=∞ case; that ingredient itself is known. Its positive-sums discussion in §VIII-B is about the two-copy Shannon conjecture and earlier two-copy min-entropy result, not our many-input positive comparison.
4. T. Lewis and J. W. Thompson, *Dispersive distributions, and the connection between dispersivity and strong unimodality*, J. Appl. Probab. 18 (1981), 76–90, [doi:10.2307/3213168](https://doi.org/10.2307/3213168): classical dispersive-order preservation. Our elementary mode alignment provides the needed peak ordering directly.
5. J. Melbourne and C. Roberto, *Transport-majorization to analytic and geometric inequalities*, J. Funct. Anal. 284 (2023), 109717, [doi:10.1016/j.jfa.2022.109717](https://doi.org/10.1016/j.jfa.2022.109717): transport and majorization antecedents. The matching of both peak and mode quantile to an asymmetric-Laplace law, followed by its finite-list application, must be distinguished from elementary order preservation and transport themselves.
6. A. Prékopa, *On logarithmic concave measures and functions*, Acta Sci. Math. (Szeged) 34 (1973), 335–343, [original article](https://acta.bibl.u-szeged.hu/14411/): classical convolution closure of log-concavity. The manuscript and Lean verify the one-dimensional instance rather than assume it.
7. B. A. Rogozin, *Estimation of the maximum of a convolution of bounded densities*, Theory Probab. Appl. 32 (1987), 48–56 (English translation), [doi:10.1137/1132004](https://doi.org/10.1137/1132004). The original comparison uses uniforms and is in the opposite direction.

Searches included primary article citations, arXiv, web-indexed research/preprint registries and discussions (Hexagon, Zenodo, Preprints.org, Palomar, ProofXiv, aiXiv, IsItSolved, Conjectures, Clopen, UnsolvedMath, MathOverflow and MathDB), using the arXiv number, authors, reverse Rogozin, log-concave gamma min-entropy convolution and asymmetric Laplace/weighted sums. Nearby MathDB results concerning a transition of Rényi order below one, the entropy curvature literature, and proposed sharp Shannon entropy-power inequalities concern different statements. Search was also repeated directly for the ten named high-volume solution repositories, separately per repository:

| GitHub repository | Default-branch code: `2510.09206`, `Rogozin` | Issues and PRs: `"2510.09206" OR Rogozin` |
|---|---|---|
| `the-omega-institute/trureturing` | 0, 0 | 0, 0 |
| `lefttosolve2/open-math-agents` | 0, 0 | 0, 0 |
| `google-deepmind/formal-conjectures` | 0, 0 | 0, 0 |
| `openai/math` | 0, 0 | 0, 0 |
| `LuminaBench/solved-conjectures` | 0, 0 | 0, 0 |
| `1337isnot1337/solved-conjectures` | 0, 0 | 0, 0 |
| `DannyExperiments/Resolved-Open-Problems` | 0, 0 | 0, 0 |
| `kolinhuang0427/open-math-results` | 0, 0 | 0, 0 |
| `frenzymath/Rethlas_results` | 0, 0 | 0, 0 |
| `MColbrook/AIM` | 0, 0 | 0, 0 |

All responses returned successfully; these searches are limited by index coverage (particularly default-branch code, text spelling, renamed identifiers and indexing delays). A broader search of TrureTuring found issues #27134 (discrete Shannon Rogers–Shephard), #25275 (entropy curvature) and #22949 (Jiange Li Conjecture 3.2), distinct from the present scalar min-entropy many-input result. No equivalent all-n result was identified. Independent priority search by a second research agent agreed. This is evidence for an independently obtained extension, not proof of absolute priority. Do not describe the common-mode theorem as a resolution of the heterogeneous independent case without qualification.

## Formal theorem-to-manuscript correspondence

All statements below use actual measures on the real line. `densityMeasure f := volume.withDensity (fun x => ENNReal.ofReal (f x))`. `convCopies μ m` is the measure convolution of `m+1` copies, not a surrogate or numerical model. `sumLaw L` is convolution of the laws of a finite list, with `dirac 0` as the empty law. `μ ≤ ENNReal.ofReal C • volume` means every measurable set has probability ≤ C times its Lebesgue measure. For a law with density it is equivalent to `f ≤ C` almost everywhere. `ModeDensity` bundles the actual pointwise nonnegative measurable integrable log-concave density, normalization, chosen point and proof that it is a global maximizer. `LogConcave` is the ordinary multiplicative interpolation inequality with strictly interior real interpolation parameter. An attained mode is not required in the general i.i.d. statement.

All declaration names below have namespace `ReverseRogozin`:

| Manuscript statement | Exact checked declaration(s) | Source module |
|---|---|---|
| Theorem 1, common mode quantile, unequal peaks | `reverse_rogozin_common_mode` | `ReverseRogozinMain` |
| Theorem 2, all scalar i.i.d. densities | `reverse_rogozin_iid_general`, `reverse_rogozin_iid_measure` | `GeneralIid` |
| Theorem 2, exact factor and attainable equality | `gammaPeak_formula`, `reverse_rogozin_iid_exponential_sharp` | `GeneralIid` |
| Lemma 3, elementary product / hazards | `logConcave_product`, `left_hazard`, `right_hazard` | `Hazard` |
| Lemma 3, integrated inequalities | `leftMass_growth`, `rightMass_growth` | `MassExponential` |
| Lemma 3, actual map and pushforward | `ModeDensity.T_contraction`, `ModeDensity.T_map`, `ModeDensity.al_reference_cdf`, `al_no_singletons` | `QuantileTransport`, `ALCDF` |
| Lemma 4, mode alignment | `mode_align`, `convolution_transport_pointwise` | `RogozinCore` |
| Actual closure, mode, convolution law | `convFun_tp2`, `tp2_lc`, `convFun_lc`, `lc_exists_mode`, `ModeDensity.conv_kernel`, `ModeDensity.conv_measure` | `Closure` |
| Theorem 5, general asymmetric-Laplace reduction | `reverse_rogozin_asymmetric_reduction` | `ReverseRogozinMain` |
| Finite replacement induction | `copies_replaced`, `arbitrary_reference_reduction` | `Assembly`, `ListAssembly` |
| Lemma 6, complementary barycentres | `lc_product_split`, `lc_split_integral`, `lc_split_peak_from_law` | `ScaledLogConcave` |
| Theorem 1 factorization | `common_split_list`, `common_mode_quantile` | `CommonRatio` |
| Truncation to fully arbitrary i.i.d. inputs | `lift_iid_no_mode` | `LiftNoMode` |
| Exact exponential / gamma law | `convCopies_al_peak`, `convCopies_exp_peak` | `SplitPeak` |

Intermediate `ClosureHyp`, `DominationHyp`, `HasModeDensity` and reference CDF conditions are not unproved axioms or remaining hypotheses of the main theorems: `closureHyp`, `dominationHyp`, `alModeDensity`, `ModeDensity.al_reference_cdf` and the density domination lemmas discharge them for the actual laws. In particular endpoint `p=0` or `p=1` is supported on only one half-line; the reference law then has exactly one exponential component, not a zero-scale real density. Gamma shape 1 has peak 1, and all later shapes are handled by exact convolution and calculus, not Stirling approximation or floating-point computation.

The no-mode proof restricts to normalized compact interior support intervals of mass α, compares their true probability laws and n-fold convolutions by nonnegative measure domination, then takes α→1. Log-concavity also ensures any pointwise violation of an almost-everywhere bound would create a positive-length interval of violations. Thus the literal pointwise formulations do not silently assume an upper semicontinuous density version.

## Independent review and local verification

A second research agent checked the hazard contraction, its behavior at p=0/1, mode-aligned convolution ordering, common-asymmetry argument, and original-source scope, and developed an independently verified closure proof. A further independent agent checked the complete latest manuscript, actual theorem statements and proof crosswalk including `GeneralIid`, `LiftNoMode`, `LCTruncate`, `ReverseRogozinMain` and `CommonRatio`; it found no outstanding mathematical corrections. This is an automated independent review, **not** a human referee report.

The dependency-closed local rebuild used the repository toolchain `leanprover/lean4:v4.36.0` (Lean commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`; Linux x86_64), Mathlib revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, and a fresh directory containing just the 23 source modules in `GeneralIid`'s local dependency closure. No private-draft `.olean` was reused. All modules compiled warning-as-error. The build contained 47 explicit axiom audits of main and bridge declarations, each with only the permitted standard axioms. A separate complete environment scan of **all 495 owned declarations across all 23 modules** independently verified that their transitive axioms are contained in `{propext, Classical.choice, Quot.sound}`. No `sorry`, `admit` proof, `native_decide`, new axiom, or unpublished external theorem premise is used. Numerical constants are exact real expressions involving factorial, exp and powers.

Local verified dependency manifest SHA-256 `62a80ca25c38a902aa4ec302f9a9ec7a2b7ad7d6b8d7ae2c73adf00628fb7d83`; build log `3964b5fc6029bb3dc787c01a24509c6d970175c1324eac6157836062ddd81931`; full-owner audit source `4f89eda20cfef88bb08bf9be3fde5b408e9348272958d56b9fa63920aaec550c`; audit output `7bc5a6f2788a0b252b0953fc5b5a454c18097ab5c1c7c5d20a4d57da14bcdb63`.

The repository checkout used for the preliminary pinned local build had HEAD `1ab34e3ffbcaedf54d166ad02ce0e627d699b3d7`. This preliminary build was outside the repository module layout. A second cold build of the final repository-layout sources checked all 24 modules (including main) with warning-as-error, and a complete scan of all 495 owned declarations in the 23 proof modules found only standard axioms. Reproduce using the scripts below. Remote CI is a separate check on the exact PR head.

## Manuscript artifact verification

Source `paper.tex` SHA-256 `be5ba21795ed86b471991d34f8a37a069112f11c0a0afc699f169301cae8f5bc`; rendered `paper.pdf` SHA-256 `62b019a508c7c65807ea37336968d7bea0ecf7af9c20cf4ffca54ddf326dd782`. Two clean successful Tectonic runs; 6 pages. All 6 pages rendered at 120 dpi and visually inspected individually: readable formulas, no truncation or clipping, references present, no layout overflow or warning in the Tectonic output. The installed pdflatex binary lacked its format file, so Tectonic was used. Recompile and visually review the exact final artifact if any manuscript changes are made. No human authorship attribution is assumed or assigned.

## Reproduction

From the repository root, configured with its pinned Lake environment:

```sh
lake build problems.fu_li_reverse_rogozin.lean.main
lake env python3 problems/fu_li_reverse_rogozin/scripts/check.py
lake env lean problems/fu_li_reverse_rogozin/scripts/audit.lean
```
The clean checker copies only the source modules to a new temporary directory and excludes the repository project build path. The full declaration audit reports unexpected axioms by name.
