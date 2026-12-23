# Verification record

## 0. Candidate selection — pass

The decisive reduction is the gcd of the numbers $q-1$ over the prime divisors of the remaining divisor count. This replaces unbounded search over integers by one bounded residue variable per exponent choice. The converse follows by Bézout's identity and Dirichlet's theorem. For cyclotomic products, exact ramified valuations and the order of a residue give a closed local criterion even for repeated indices. These are structural results, not just computed cases.

## 1. Statement and priority — pass for the stated effective scope

The source is Abel, Lauer and Redi, Acta Comment. Univ. Tartuensis Math. 25 (2021), 107–117, DOI [10.12697/ACUTM.2021.25.07](https://doi.org/10.12697/ACUTM.2021.25.07), printed p. 117. Problems 2 and 3 ask respectively for all attained divisor counts and all relative tau-numbers using the polynomial coefficients. The theorem decides individual membership exactly and parametrises all solutions for each count; it does not assert a global closed-form spectrum for arbitrary polynomials or decide Problem 1 (infinitude across all counts).

The original article was checked in full, including its p. 113 Proposition 1, which uses Dirichlet to preserve a count from a coprime witness. [Colton (1999), Theorem 5](https://cs.uwaterloo.ca/journals/JIS/colton/joisol.html) is the antecedent for $Q=X$; [Muttika (2023), Theorem 3.1, pp. 16–18](https://dspace.ut.ee/bitstreams/df20b790-5ecb-488b-99e6-202b65ac8a7a/download) is a congruence criterion for the restricted two-prime case. [Previous priority record](../zelinsky_cyclotomic/verification.md) documents the detailed 23 December 2026 direct tree, registry and literature screens for relative tau-numbers, including the ten high-volume stores in PRIORITY.md, TrureTuring's targeted recursive trees, Palomar API and cross-project registries. A repeat direct issue/PR query across all ten high-volume stores returned only unrelated records (11 TrureTuring, 5 Left to Solve, 1 Formal Conjectures, zero in the remaining seven). A new search on the same date for `tau-numbers relative`, `possible values`, `divisor count spectrum`, `Abel Lauer Redi Open Problem 2`, `Muttika`, and the equivalent prescribed-count problem did not find an identical general criterion. The 1981 Spiro dissertation was inaccessible in full; the 1986 published coprimality asymptotics concern a different conclusion. These limits prevent a guarantee of chronological priority. The closest earlier results are cited in the paper.

## 2. Mathematical review — pass

An independent mathematical and statement-to-formalisation review reconstructed the full proof, including unit and nonunit constant terms, $T=1$, the zero polynomial, negative coefficients, all multiplicative partitions and the empty template; the necessity and sufficiency of infinitely many solutions; the odd-prime and two-adic cases with repeated and empty cyclotomic families. The proof developer and independent reviewer checked the examples, the exact source scope and use of Dirichlet. A further reviewer did not complete their review; no mathematical objection was supplied. No claim is made beyond the independently verified scope.

## 3. Formal and computational evidence — pass

Pinned Lean 4.36.0, mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842. Clean exact build of the six modules under `warningAsError`; all 20 audited declarations use exactly `propext`, `Classical.choice`, `Quot.sound`. No proof holes or external hypotheses. Dirichlet, cyclotomic roots and the Chinese remainder theorem are formalised in mathlib.

| Paper | Lean declarations |
| --- | --- |
| Theorem 1 | `TauDecision.exact_decision`, `acceptsList_correct`, `polyList_surjective` |
| Corollary 1 | `TauDecision.finite_solutions_description`, `infinite_solutions_iff`, `infiniteList_correct` |
| Theorem 2 | `TauDecision.template_correct`, `realize_template_primes`, `all_solutions` |
| Theorem 3 | `TauSpectrum.exact_cyclotomic_spectrum_positive`, `infinite_cyclotomic_spectrum` |

Run from this directory using Python and SymPy 1.14.0:

- `python scripts/verify.py`: complete residue and fibre comparison by independent multiplicative partitions for $1\le T\le500$; 103,000 polynomial/count tests; 1,448 actual residue witnesses for $T\le70$; two incorrect variants rejected.
- `python scripts/verify_spectrum.py`: 203,881 mixed-index and 291,973 small-index family/count tests including repetition, compared with exact residue evaluation; multiplicity mutation rejected at $T=175$.
- `python scripts/check_decision.py`: 856 actual positive certificates, 1,992 negative instances, and 4,450,000 bounded integer/polynomial cross-checks. The example $T=119$ was independently checked.
- Independent additional checks compared 329,040 cyclotomic family/count pairs (1,371 families, $T\le240$) against direct modular evaluation; all matched.

These computations supplement the universal Lean theorems.

## 4. Manuscript and repository — pass

The exact final TeX was compiled twice with stable references, no build warnings; all four PDF pages visually inspected. Primary citations and examples were checked; the paper and Lean statements use the same domain and scope. No human authorship is claimed. The paper explicitly distinguishes the effective parametrisation from a closed-form global classification.

## 5. Release

Local gates pass for the stated scope. Repository CI and the global axiom audit must pass on the final PR head before merge.
