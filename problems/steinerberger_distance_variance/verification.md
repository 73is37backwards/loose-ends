# Verification — 25 December 2026

## Gate 1 — source and candidate review: pass

The exact fixed-volume variance and convexity questions in Steinerberger's 31 March 2026 version (§28, p. 30) were read from the indexed primary PDF by independent readers. Lavault's primary preprint, including its explicit remaining questions (§7, pp. 17–18), and the related interaction-energy literature were checked. See [priority](priority.md) for precise differences, dates, source-access limitations and the independent searches in mathematical and high-volume solution repositories. No absolute-priority claim is made.

## Gate 2 — mathematics and independent review: pass

The full proof was independently reconstructed. Particular adversarial checks included the weak rather than global strict spherical concavity in dimension three; uniqueness of the equal-moment shell; infinity of cost for divergent second moment; closed/open spherical boundaries; bounded and unbounded competitors; exact small-cavity finite exchange and all-positive polynomial coefficients; the three dimension-four regimes and rational margins; the actual radius-ratio distribution (not a stationary model); and uniform high-dimensional errors for profiles with no upper bound on the log-ratio. In dimension five the full radial integral and degree-16 derivative identity were independently rederived, the Möbius sign change and endpoint bracket checked, and global optimality over arbitrary equal-volume domains verified. Independent source, proof, formal-statement and manuscript readers found no unresolved objection.

Lavault's one-dimensional theorem and small-cavity comparison and the classical ball constants are credited; each is independently derived in the formalization. No published theorem is an implicit or explicit mathematical premise of the headline declarations.

## Gate 3 — exact formal and computational evidence: pass locally

Pinned Lean 4.36.0, mathlib revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842. The final public module layout was built successfully with:

    lake build problems.steinerberger_distance_variance.lean.main

A separate cold build copied the 101 exact Lean sources into an empty output tree, removed the repository's project build directory from the Lean import search path, and recompiled all 101 modules from source with warnings treated as errors, using the pinned Mathlib dependencies. It completed successfully. An additional Lean.collectAxioms scan audited all 1,885 declarations belonging to the 100 non-entry-point modules, including generated declarations, and found no axioms outside propext, Classical.choice, Quot.sound. The entry point prints eight headline axiom checks. No proof placeholders, custom axioms, native decision shortcuts or external implementations are used. Exact source and artifact hashes are in [SHA256SUMS](SHA256SUMS).

### Statement-to-formalization crosswalk

| Manuscript assertion | Exact Lean declaration in namespace DistanceVariance | Scope |
| --- | --- | --- |
| Theorem 1, d=1–4 | steinerberger_low_dimensions ([LowDimAll](lean/LowDimAll.lean)); exact_low_dim_ball ([LowDimValues](lean/LowDimValues.lean)) | Arbitrary prescribed finite positive volume; all completed Lebesgue domains, extended variance and exact sharp value/equality iff translated ball a.e. |
| Theorem 1, d≥5 | steinerberger_high_dimensions ([MainClassification](lean/MainClassification.lean)); steinerberger_optimal_parameters ([OptimalParameters](lean/OptimalParameters.lean)) | Centered genuine-annulus optimizer exists; every optimizer is a translated genuine annulus in ordinary radius coordinates; no convex representative; compact nonempty optimal parameter set and global-vs-radial minimization equivalence. |
| Lemma 2 and Theorem 3 | spherical_concavity_all, spherical_strict_concavity_all ([DimensionKernel](lean/DimensionKernel.lean)); steinerberger_matched_shell ([FixedMoment](lean/FixedMoment.lean)) | Actual spherical kernel, actual conditional-product probability measures, all completed centered domains of finite positive volume and finite second moment; unique radius pair, strict mean and variance comparison unless equal a.e. The Lean proof of rigidity uses strong negative type, so it only needs weak spherical concavity. |
| Prior small-cavity comparison (Section 5) | lavault_small_cavity ([SteinerbergerFullShape](lean/SteinerbergerFullShape.lean)) | Actual unit-ball volume, all d≥5, strict variance gain from finite mass exchange. |
| Section 6, d=5 exact unique radius | steinerberger_five ([FiveComplete](lean/FiveComplete.lean)) | All positive finite volumes, actual conditional-product variance; unique interior polynomial root with exact rational isolating interval; every optimizer has that ratio, any two equal-volume minimizers agree after translation a.e. |
| Theorem 4, high-d | optimizing_unit_ball_profiles_exist ([MainClassification](lean/MainClassification.lean)); HighDimComplete.geometric_optimal_radii ([HighDimComplete](lean/HighDimComplete.lean)) | True optimizing shells exist for every d≥5. For **every** eventual sequence of ordinary optimizing radius pairs and unit-ball volume, convergence to unique positive root and actual second-order optimal value, with d=n+3 an immaterial reindexing. |
| Uniform expansion underlying Theorem 4 | HighDimExpectation.model_variance_uniform ([HighDimExpectation](lean/HighDimExpectation.lean)); HighDimPolar.actual_model_variance_eq ([HighDimPolar](lean/HighDimPolar.lean)); HighDimFinal.actual_optimizer_limit ([HighDimFinal](lean/HighDimFinal.lean)) | Exact normalized radial-beta geometric law and explicit uniform error Oδ(d⁻³) for every finite L≥δ>0, not just fixed L; geometric cutoff and optimizer comparison supply the scalar limit's entire hypotheses. |

The primary public audit is [lean/main.lean](lean/main.lean). Extended variance is the ENNReal variance of actual distances under two independent copies of conditioned Euclidean Lebesgue measure. Borel representatives implement the completion of Lebesgue measure, and sets of infinite second moment are not assigned a falsely finite value.

### Independent checks

Run from the repository root:

    python3 problems/steinerberger_distance_variance/scripts/check.py
    python3 problems/steinerberger_distance_variance/scripts/check_five.py

Both pass using only Python's standard library. The first independently verifies the exact cavity numerator and negative control, exact rational low-dimensional margin bounds, and representative numerical radial-beta quadrature (not a universal proof). The second independently reconstructs the rational five-dimensional numerator, denominator and critical polynomial, verifies all 17 transformed coefficients and the root isolation by exact fractions, and rejects an incorrect constant sign. Its optional exact rational optimum enclosure is 0.095926637361 < V < 0.095926637362 in the unit-ball-volume normalization. No numerical experiment is used as a proof of a universal mathematical statement.

## Gate 4 — manuscript and repository: pass

The final TeX was compiled twice with Tectonic, all references stabilized, and the nine pages independently inspected and rechecked for overflow, visible equations, page breaks, citations and scope. Final TeX SHA-256: 29b9506b3526a933b6a0da4fbfe6dd2f15b45bab5a446c887feee372446d5ac3. PDF SHA-256: 9f62f6598066369f5f0d56952ed14735c9a32fa0099e546f018bd9312d16d52c. The README, index, proof, code and attribution match. The scope does not assert uniqueness of the radius in dimensions at least six. No human authorship or external peer review is asserted.

Rebuild the PDF with:

    cd problems/steinerberger_distance_variance
    tectonic paper.tex

## Gate 5 — release

All pre-PR mathematical, independent-review, exact local build, audit, reproducibility and visual gates pass. Exact-commit full repository CI, including the global axiom audit, must pass before acceptance or merge. This final remote gate is tracked in the pull request; it is not claimed complete based on the local check.
