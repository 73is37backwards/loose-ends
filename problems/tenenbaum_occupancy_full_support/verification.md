# Verification record

## Scope and priority

The precise result is full support on [0,1] and strict increase of the distribution function on that entire interval, for the common limiting law of all three dyadic endpoint conventions. The [1981 remark, p. 19](https://doi.org/10.5802/aif.815) says the distribution should be continuous and increasing; its French wording does not explicitly require strict increase. [Tenenbaum (2013), p. 7](https://tenenb.perso.math.cnrs.fr/PPP/Erdos-100.pdf) asks about discontinuities, answered by the [companion proof](../tenenbaum_dyadic_occupancy_continuity/). The present theorem is a strengthening, not a claim that the exact strict-increase formulation was posed in 1981.

Primary literature and equivalent-reformulation searches, modern problem registries and formal proofs found no exact prior full-support theorem. Hall–Tenenbaum's 1988 book is the closest background reference; the full relevant chapter was not accessible for independent examination, so absolute priority is not asserted. The published existence and small-ratio results, Uyar's 2026 approximation, and the explicit Rosser–Schoenfeld reciprocal-prime inequality are cited precisely in the companion and current papers.

## Mathematical review

An independent reviewer who did not develop this proof reconstructed the submultiplicativity, wider-tail separation, convergence to one, finite-cylinder independence, prime-power formula, and selection of two primes in fixed-width log intervals. The final theorem and literal arithmetic thresholds were separately crosschecked; the final manuscript uses the same incremental lower-geometry argument as the Lean proof. No unresolved mathematical objection remains.

## Formal verification

[Main.lean](lean/Main.lean) contains:
- `OccupancySupport.occupancyLaw_full_support`: for all 0 ≤ a < b ≤ 1, the common model measure of Ioo a b is strictly positive.
- `OccupancySupport.tenenbaum_occupancy_strict_increasing`: a continuous monotone limiting CDF, strictly increasing on Icc 0 1, with complete real-cutoff limits for all three bin conventions.

The only external inputs are those already stated in the companion: the quantitative Mertens estimate, Uyar collision and mixing estimates, and the Hall–Tenenbaum lower-tail upper bound. No additional prime-gap estimate is assumed.

| Manuscript | Lean |
| :--- | :--- |
| Lemma 2: width scaling and submultiplicativity | Width, Submultiplicative |
| Lemma 3: wider rough-part lower bound | LowerGeometry, LowerLimit |
| Lemma 4: rough tail approaches one, positive independent cylinder | Tail, TailProbability, Cylinder |
| Section 4: two-prime-power formula and density | TwoPrimeCore, CoreDense |
| Theorem 1: full support and strict CDF | SupportEndpoint, Main |

All 11 new repository-qualified modules compile under Lean 4.36 with warnings treated as errors. The audited declarations use only standard axioms (propext, Classical.choice, Quot.sound).

## Independent finite diagnostics

Run `python3 scripts/check.py`. Exact rational interval operations check 122,500 product and lower-separation inequalities and 165 two-generator configurations. The numerical diagnostic checks 45 actual two-prime-power instances. A negative control detects loss of the stipulated separation. All tests passed; the tests are supplementary, not the proof.

## Manuscript and release gates

The exact TeX was compiled twice with Tectonic, all four pages visually inspected, and the links and references checked. No unresolved references or layout warnings.

- Exact question and priority: PASS, with the historical priority limitation recorded above.
- Mathematical scrutiny: PASS, independent reconstruction and exact statement review.
- Formal and computational evidence: PASS locally, no proof holes or custom axioms.
- Manuscript and repository: PASS, exact artifact and links.
- Release: pass. Repository-wide build and axiom audit passed on main commit [679ba29](https://github.com/73is37backwards/loose-ends/commit/679ba294a4f650b8e1d6599c70c024109874dbdb), [CI run 51320644930](https://github.com/73is37backwards/loose-ends/actions/runs/51320644930): 455/455 requested declarations used only standard axioms.
