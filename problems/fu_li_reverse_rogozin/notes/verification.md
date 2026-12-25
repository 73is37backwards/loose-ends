# Verification record: full scalar reverse Rogozin

## Original statement and exact scope

Fu–Li v4 (9 November 2026), Theorem 1.2 and Remark 1.3, establishes the comparison for two scalar independent log-concave random variables matched individually to exponential input peaks and leaves the comparison at three or more inputs and in higher dimension open. The result here proves the entire finite nonempty scalar independent-list comparison, including arbitrary different peaks and asymmetries and density representatives not initially attaining a mode. Sharpness is for every prescribed positive peak vector; no characterization of all equality cases is claimed. The higher-dimensional and other entropy questions remain open here.

The original and reference sums are actual probability measures; a density peak is the least constant $C$ such that $\mu\leq C\,dx$. The input pointwise supremum equals that intrinsically defined peak for each log-concave density. Matched exponentials use exactly the individual reciprocal peak scales. The independent random variable formulation uses literal mutually independent measurable families on arbitrary probability spaces with actual matching pushforward probability laws.

| Component | Lean declaration or module |
| :--- | :--- |
| Actual asymmetric Laplace reference and ordered contraction | `ReverseRogozinMain`, `QuantileTransport`, `MassExponential` |
| Actual log-concave mode-free representative, exact peak | `USCRepresentative`, `GeneralDensity.peak_le_iff`, `GeneralLists` |
| Elementary exponential matching and one-crossing weighting | `Heterogeneous.match_exp_at`, `Heterogeneous.two_side_crossing_sets`, `Heterogeneous.H_match_compare` |
| Exact log-affine split and general weighted split | `Heterogeneous.J_split`, `Heterogeneous.logAffine_weighted_split`, `Heterogeneous.weighted_split` |
| Actual AL endpoint domination | `Heterogeneous.al_endpoint_transfer` |
| Log curvature for arbitrary positive hypoexponential sums | `Heterogeneous.hypoCore_score_shape`, `Heterogeneous.hypoCore_score_strict` |
| Actual layer overlaps and sign alignment | `Heterogeneous.hypoLevelModel_nonempty`, `Heterogeneous.exponential_alignment` |
| Nonempty general finite list domination | `Heterogeneous.reverse_rogozin_heterogeneous` |
| Actual sum peaks and equality witnesses for arbitrary peak vector | `Heterogeneous.reverse_rogozin_heterogeneous_peaks`, `Heterogeneous.reverse_rogozin_heterogeneous_sharp` |
| Independent actual random variables, min-entropy | `Heterogeneous.reverse_rogozin_independent_fin_entropy` |
| Sharp gamma bound for equal peaks without identical distributions | `Heterogeneous.reverse_rogozin_equal_peak` |

All declarations in the table are in the `ReverseRogozin` namespace, with the displayed subnamespaces where appropriate. The former sharp i.i.d. and common-mode-quantile theorems remain checked as special cases. The new full result uses no Fradelizi–Guédon localization premise, no assumption of analytical expansions at zero, no common asymmetry, and no further mathematical axioms. The exact weighted integral split is proved by elementary matching to a log-affine function, not imported as a hypothesis of the final result.

## Pinned toolchain and reproducibility

Lean 4.36.0, mathlib revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. Full public repository-layout build for all 55 modules (including main) succeeded; all headline statements compiled with standard axioms only. A complete `Lean.collectAxioms` scan of **all 1112 owned declarations in 54 proof modules** found only `propext`, `Classical.choice`, and `Quot.sound`. A separate dependency-closed cold rebuild of all 55 modules used the pinned dependency caches and warnings-as-errors, without the repository's existing project build directory. No `sorry`, `admit`, `native_decide`, additional axioms, or unformalized external mathematical theorem premise is used.

From the repository root:

```sh
lake build problems.fu_li_reverse_rogozin.lean.main
lake env python3 problems/fu_li_reverse_rogozin/scripts/check.py
lake env lean problems/fu_li_reverse_rogozin/scripts/audit.lean
```

The previous i.i.d./common-quantile version passed complete remote CI at its exact earlier commit. The full scalar extension is independently verified locally and must pass complete repository CI on its own final head. See [final priority audit](priority.md) and [independent priority recheck](priority-independent.md) for precise distinctions from earlier proofs.

## Independent mathematical checks

Independent researchers reconstructed the elementary log-affine weighted split, exact exponential matching and single crossing, monotonic tail scales and endpoint transfer, hypoexponential score curvature via integrating factor, and level-center sign alignment. All extended conclusions were checked against literal Lean interfaces and the primary source. The direct Fin-indexed entropy theorem additionally removes ambiguity about independence and actual random variables. No human referee report or absolute priority certification is claimed.

## Manuscript artifact

Final 13-page TeX and PDF compiled twice with Tectonic without warnings. TeX SHA-256 7b8affe15ae4540e61eb1c9aa7e561a05e3b0c56b953d6575be71d84014b6a2f; PDF SHA-256 5d77d9c2e4ad91984c88c26f8f33c794e0373be297e8af6ff032338e22b7e20f. The [independent audit](independent-audit.md) records the exact review scope and visual inspection.
