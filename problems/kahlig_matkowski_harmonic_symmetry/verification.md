# Verification record

## 0. Candidate selection — pass

The key is an elementary logarithmic cancellation. Taking $g(x)=xe^{-x}$ makes $g(t)/t=e^{-t}$, and the particular choice of $f$ makes the whole argument of the inverse the geometric mean of $g(x)$ and $g(y)$. The proof is short, conceptual and gives a counterexample to a published open question, not a numerically isolated case.

## 1. Statement and priority — pass for the stated scope

The original paper is Peter Kahlig and Janusz Matkowski, *Generalization of the harmonic weighted mean via Pythagorean invariance identity and application*, Ann. Math. Siles. 34(1) (2020), 104–122, [DOI 10.2478/amsil-2020-0015](https://doi.org/10.2478/amsil-2020-0015). The exact definition is Theorem 1, formula (1), p. 111; the question is Problem 1, p. 118. The proposed example satisfies all four strict monotonicity hypotheses and the additional condition (2) of Theorem 1(ii), and the cancellation also implies (3). It refutes the forward implication of the proposed equivalence. The restricted results in Propositions 3 and 4 concern linear $f$ or power $g$, neither of which holds here.

Priority search, 23 December 2026: exact DOI/title, authors plus symmetry, counterexample, exponential/logarithmic generator, and generalized harmonic mean. Crossref indexed no citations; OpenAlex W3043340150 indexed two. Both primary citing papers were checked: Głazowska–Matkowski [2022](https://doi.org/10.1007/s00025-022-01608-5) and [2025](https://doi.org/10.1007/s00010-025-01220-2) concern the different mean $H_f=xy/A_f$ (or its transposed variant), not symmetry with free $g$. Search of issues/PRs for the ten large stores in PRIORITY.md found no exact match. Direct HEAD tree searches of the ten and three aggregators found no specific match. TrureTuring HEAD ed770513…: targeted recursive Blueprint (52,157 paths), D5 Lean (34,355), Library (4,707), Problems (3,224), no matching work. Left to Solve HEAD 02725ffb…: statements 52,426 paths, no match; proofs tree truncated, direct PR/issue search gave unrelated Matkowski results only. Direct registry/page searches (TrureTuring, Left to Solve, ProofXiv, Palomar, Is It Solved, Trough, Open Proof Network, Davis, Evidence Press, Math Release Atlas, AI Proof Watch, Orchard, aiXiv and others) found no matching counterexample. Conjectures.io returned HTTP 522; UnsolvedMath returned HTTP 429; MathSciNet was blocked by robots. These are bounded screens, not a priority guarantee.

## 2. Mathematical review — pass

An independent reviewer reconstructed the full proof from the original question, checked $f$ and $g$ positivity, their respective strict monotonicity conditions, the inverse's domain without circularity, strict internality and symmetry, and all three failures off the diagonal. The reviewer independently proved the strict harmonic comparison using convexity, then formalized an elementary logarithmic proof. The exact source definitions and the finite rational witness were checked. No unresolved mathematical objection remains.

## 3. Formal and computational evidence — pass

Pinned Lean 4.36.0, mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842. Clean exact build under warningAsError; six headline declarations audited; no proof holes or external hypotheses. Audit declarations use only `propext`, `Classical.choice`, `Quot.sound`.

- `HarmonicSymmetry.problem_one_counterexample`: all strict monotonicity/positivity hypotheses, inverse defined internally, symmetry, strict mean property and failure of all three equalities off diagonal.
- `HarmonicSymmetry.exact_witness`: $x=3/8$, $y=5/12$ lie inside the interval and violate $A_f=A$.
- `HarmonicSymmetry.rhs_identity`, `Hfg_gt_harmonic`: cancellation and strict comparison.
- `KahligMatkowskiComparison.phi_harmonic_lt_avg`, `phi_harmonic_lt_avg_on_I`: independent strict logarithmic comparison.

Run `python scripts/verify.py` (mpmath, 70-digit arithmetic). All 14,520 ordered off-diagonal pairs, 121 diagonal cases and four independently bisected inverse checks passed. Largest product-identity residual $1.36\times10^{-71}$; smallest positive transformed harmonic gap $1.16\times10^{-9}$. The mutant with the ordinary arithmetic generator is rejected. An independent reviewer also evaluated all 14,520 pairs using a separate implementation. Numerical checks supplement the universal proof.

## 4. Manuscript and repository — pass

The final paper states only the exact refutation and the stronger failures, with no claim of global classification of means. All pages of the final PDF visually inspected after two successful TeX runs. The paper and the exact theorem agree. No human authorship claimed.

## 5. Release

All local applicable gates pass. Repository level CI and axiom checks must pass on final PR head before merge.
