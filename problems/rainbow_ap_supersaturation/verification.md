# Verification

The Lean 4.36 proof checks the linear lower bound, including all new averaging, residue-discrepancy, counting and numerical estimates. Its explicit hypothesis `RainbowAmplification.finiteRainbowTheorem` is the published Axenovich–Fon-Der-Flaass (2004), Theorem 3; that external result is not itself formalised in this repository. The superlinear refinement in the paper is a mathematical corollary, not a separately formalised claim.

Headline declaration: `RainbowAmplification.conjecture_2003`. It depends only on the standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`); the external finite existence theorem appears as a premise, not as an added axiom. An elementary binomial prime bound in the manuscript is replaced in Lean by Mathlib's Chebyshev inequalities.

The manuscript uses the exact strict threshold from the 2004 result. Progressions are represented by their starting point and positive common difference; translating an interval preserves this encoding.

The repository-qualified modules build in dependency order: Avg, Smooth, Energy, Residue, Discrepancy, Slice, Extraction, BadBound, Scale, Numeric, Translation, main.
