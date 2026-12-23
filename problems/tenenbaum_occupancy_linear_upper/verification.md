# Verification record

## Scope and priority

[Tenenbaum (2013), p. 7, equation (15)](https://tenenb.perso.math.cnrs.fr/PPP/Erdos-100.pdf) records the estimates $z/\sqrt{\log(2/z)}\ll F(z)\ll z\log(2/z)$ and explicitly asks for improvements. The result here proves $cz\le F(z)\le Cz$ for every $0<z<1$ for positive absolute constants, so the sharp order at zero is linear. It does not assert an asymptotic equivalent or a leading constant. The same limiting CDF is continuous and strictly increasing on [0,1] under all three dyadic endpoint conventions.

The earlier bound is due to [Hall–Tenenbaum (1988)](https://doi.org/10.1017/CBO9780511566004), Chapter 4; the author version of the 2013 survey and the recent Uyar formalization of the upper estimate confirm its exact scope. Independent English/French literature, problem registries and formalization searches did not locate an equivalent sharp-order result. The full relevant chapter of the 1988 book was not accessible for independent examination, so absolute priority is not asserted. The quantitative Mertens estimate is Rosser–Schoenfeld (1962), p. 70, inequalities (3.17) and (3.20).

## Mathematical review

Multiple independent reviewers reconstructed the upper-bound argument, including the exact autocorrelation representation, finite Cauchy–Schwarz, signed-weight counting, largest fresh-prime overcounting, uniform prime window estimate, exact product tilt, square moment increment, finite stopped sum (including the crossing increment), conditional remaining visits and weighted survival bands, finite-horizon tail probability, geometric powerful-part coupling, and cofinal cutoff limit. The final manuscript uses finite horizons and a finite-coordinate reduction, avoiding an unverified infinite change of measure. The lower bound is proved in the [companion](../tenenbaum_occupancy_linear_lower/).

## Formal verification

The final theorem is Occupancy.tenenbaum_occupancy_linear_order in [Main.lean](lean/Main.lean). It gives the common continuous monotone CDF, strict increase on the closed unit interval, limits 0 and 1, all three literal real-cutoff arithmetic laws, and two-sided absolute linear inequalities for all positive real thresholds less than 1.

The new upper estimate of the geometric-prime model assumes only the published quantitative reciprocal-prime theorem. The arithmetic law identification and joint continuity statement use the same previously established explicit approximation and small-ratio inputs as the [continuity theorem](../tenenbaum_dyadic_occupancy_continuity/). All new inferential steps are proved in Lean. All 29 repository-qualified modules compile under Lean 4.36 with warnings treated as errors, and 14 selected headline and supporting declarations use only standard axioms (propext, Classical.choice, Quot.sound). A separate final reviewer compared the actual combined theorem, the squarefree bound and the finite coupling against the manuscript.

| Manuscript | Lean |
| :--- | :--- |
| Section 2: finite likelihood and bounded visits | UpperLR, UpperCond, UpperRemaining, UpperBands, UpperConcrete; companion lower modules |
| Section 3: deterministic energy and squarefree identity | EnergyDefs, Pulse, SignedTransport, SignedPairs, Bounds, SquarefreeGeometry |
| Lemma 3: fresh-block first and second moments | WeightedSigns, MaskedSigns, PrimeBlock, BlockMean, BlockMoment |
| Section 4: stopped energy bound and finite squarefree estimate | UpperStop, UpperAccumulated, UpperStoppedTail, UpperTests, UpperFresh, UpperAssembly, UpperSquarefree |
| Section 5: finite coupling and limit for full exponents | PowerfulCore, PowerfulGlobal, PowerfulDeterministic, PowerfulProbability, PowerfulLimit |
| Theorem 1: matching order and literal CDF | Main; companion LowerMain and full-support Main |

## Independent finite checks

Run python3 scripts/check.py. Exact rational diagnostics verify 256 signed-correlation identities, 192 energy increment comparisons and 16 tilted finite masks; the negative control detects omission of the neutral pattern. All checks passed. These finite checks are supplementary, not the proof.

## Manuscript and release gates

The exact TeX source was compiled twice with Tectonic, all six pages visually inspected, and references and links checked. No unresolved references or layout warnings.

- Exact question and priority: PASS, with historical scope and bounded-search limitation.
- Mathematical scrutiny: PASS, independent reconstructions and equation checks.
- Formal and computational evidence: PASS, exact integrated build and independent diagnostics.
- Manuscript and repository: PASS.
- Release: pass. Repository-wide build and axiom audit passed on main commit [679ba29](https://github.com/73is37backwards/loose-ends/commit/679ba294a4f650b8e1d6599c70c024109874dbdb), [CI run 51320644930](https://github.com/73is37backwards/loose-ends/actions/runs/51320644930): 455/455 requested declarations used only standard axioms.
