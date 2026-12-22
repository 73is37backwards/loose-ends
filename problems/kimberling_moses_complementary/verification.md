# Verification

The unique complementary solution for all positive multipliers $p,q$ with $\gcd(p,q)\ge2$ is formalized in Lean 4.36. The proof constructs both sequences block by block; verifies positivity, strict increase, disjointness and coverage; establishes the equation by quotient-remainder arithmetic; and proves uniqueness by strong induction on the value being assigned to a range.

Headline declarations:

- `KimberlingMoses.exists_unique_general` and `KimberlingMoses.general_unique` (existence and uniqueness, with the explicit formulas);
- `KMComplement.equation`, `A_strictMono`, `B_strictMono`, `complementary` (construction);
- `KMComplement.A_residues`, `A_recurrence`, `B_recurrence` (general periodicity);
- `KMComplement.original_formula`, `original_initial`, `original_A_recurrence`, `original_A_residues`, `original_B_recurrence` (the complete corrected statements of Conjecture 6);
- `KMComplement.printed_A_modulus_counterexample`, `printed_B_recurrence_counterexample` (both printed parameters fail exact finite cases).

Every declaration compiles with only the standard axioms `propext`, `Classical.choice`, and `Quot.sound`, or a subset thereof. The finite counterexamples use only `propext`.

An independent Python calculation constructs the complementary sequences greedily, without using the closed formulas, and then compares the results and the two translation identities. Run `python3 scripts/check.py` from this problem directory. The observed result is:

```text
145 parameter pairs; 17400 a-terms; 377022 b-terms; all checks passed.
```

This bounded test is supplementary evidence, not the proof. The two-page PDF was built with Tectonic, references resolved, and both pages visually inspected.

## Source and priority screen

The original statement is [Kimberling–Moses (2021), Section 3, Conjecture 6, printed p. 8](https://cs.uwaterloo.ca/journals/JIS/VOL24/Kimberling/kimb23.pdf#page=8). The special case $h=k=2$ is their Theorem 3. Conjectures [14–16](https://the-omega-institute.github.io/trureturing-mdbook/Blueprint/D5/S1/Recurrence/KimberlingMosesConjectures14To16.html) and [20](https://the-omega-institute.github.io/trureturing-mdbook/Blueprint/D5/S1/Recurrence/KimberlingMosesConjectureTwenty.html) have separate formal treatments in trureturing. [Ashburn (2026), arXiv:2611.36931v1](https://arxiv.org/abs/2611.36931), concerns other linear complementary equations and a 2019 mex conjecture. Searches for the article title, authors, Conjecture 6, and the generalized equation located no prior treatment of the corrected general parameters or the two-multiplier theorem. This is a targeted screen, not proof of priority.
