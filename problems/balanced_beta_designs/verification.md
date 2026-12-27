# Verification

## 1. Statement and priority — pass, with recorded search limits

The literal theorem covers every nontrivial beta(R) design with v=2k, d=k−2R>0, R≥2. It settles the nontrivial reading of Bannai–Noda (2016), §6, Problem 3, and the remaining odd radii in Godsil (1995), §9. Radius one, complementary pairs and singleton codes are excluded from the claim. Even radii follow from the prior ordinary Johnson theorem, and the Noda congruence-class exclusions are also prior. [Priority and exact source comparisons](notes/priority.md) document the 27 December 2026 refresh, including stronger statements and mixed cap types. No guarantee of absolute priority is made.

## 2. Mathematical review — pass

The proof was independently reconstructed from finite-set definitions and primary sources; the reviewer checked the quotient spectrum, incidence moments, exact prime Kummer localization, Steiner constraints, two-logarithm estimates, every cutoff and the antipodal graph reductions. Both the exact graph-path conventions and the d=0 and R=1 boundaries were checked. No unresolved mathematical objection remains. The [written proof](notes/proof.md) identifies each dependency. No human peer review is claimed.

## 3. Formal coverage — pass

Repository-pinned Lean 4.36.0 and Mathlib v4.36.0. All 50 modules and the actual final entry point passed two independent builds, with the second using a clean proof build directory (7,303 total Lake jobs, including dependencies); no warnings or build errors. Both complete kernel axiom audits match byte for byte: 2,341 owned declarations, including 2,100 theorem declarations, no unsafe declarations, and only the standard axioms `propext`, `Classical.choice`, and `Quot.sound`.

The exact headline declarations are in [main.lean](lean/main.lean):
- `BalancedBeta.bannai_noda_problem_three`: literal coverage formulation and maximum intersection bound, d>0.
- `BalancedBeta.odd_graph_odd_radius_nonexistence`: literal odd-graph walks of radius 2R−1 with at least two centers.
- `BalancedBeta.godsil_odd_graph_no_nontrivial_perfect`: all radii e≥2, using the prior even-radius theorem.
- `BalancedBeta.r2_no_balanced`, `BalancedBeta.beta_nonexistence_three`, and `BalancedBeta.beta_nonexistence_four`: standalone complete cases with no analytic premises.

The general balanced and odd-radius results have two **explicit published theorem premises**, not added Lean axioms: Laurent, [Acta Arithmetica 133 (2008), Corollary 2, Table 1, p. 328](https://doi.org/10.4064/aa133-4-3), prime specialization m=10, C₂=25.2; and Axler, [INTEGERS 18 (2018), A52, Theorem 4, p. 4](https://math.colgate.edu/~integers/s52/s52.pdf), second assertion. The Godsil all-radii corollary adds Etzion–Zhang–Zhong, [arXiv:2609.23128v5, Theorem 1.1](https://arxiv.org/abs/2609.23128v5), for the already-known even branch. These published statements have not been independently formalized here; the proofs of every new inference are checked.

## 4. Independent computation — pass

- Exact finite certificate: all 1,550 admissible cases with 5≤R≤23 and k<10,000 (882 skipped-prime-power witnesses, 658 repeated-prime divisibility witnesses, 10 coprime-divisor witnesses); four corrupted controls rejected.
- Exact Pell enumeration: 528 parameter pairs below the 2^1000 cutoff; 264 even parameters, of which the two trivial k=2,6 meet both triangular-root tests. The one-root k=58 is a negative control.
- All 373 comparison-prime ranges and finite upper and lower mass comparisons independently reproduced.
- 68,844 exact Johnson pair-shell recurrences, 12,960 containment identities, four valid beta designs and 1,070 quotient vertices, 215,903 actual graph-distance pairs, seven rejected negative controls.
- 3,175,311 ordered pairs in odd graphs O_(m+1), m=0,…,6, with 25,153,166 checks of each parity-radius formula. Fano radius one, singleton at radius at least the diameter, and whole-space radius zero are valid controls.

Reproduce from the repository root:

```sh
lake exe cache get
lake build problems.balanced_beta_designs.lean.main
lake env lean .github/axioms.lean
python problems/balanced_beta_designs/scripts/verify_bounds.py
python problems/balanced_beta_designs/scripts/verify_lean_tables.py
python problems/balanced_beta_designs/scripts/verify_finite_literal.py problems/balanced_beta_designs/lean/FiniteCases.lean
python problems/balanced_beta_designs/scripts/check_combinatorial.py
python problems/balanced_beta_designs/scripts/check_odd_graph_lifts.py
```

The independent arithmetic and graph checks support the universal Lean proofs; finite exclusions also use exact kernel certificates.

## 5. Notes and release — pass locally; CI to be checked on the PR

The proof note is unsigned; no author attribution or paper is included, so the PDF gate is not applicable. The theorem statements, proof and external premises are cross-checked. The local website quick and published checks both passed (95 problems, 606 published files); the repository checks audit the new main declarations. No merge is requested by this record.
