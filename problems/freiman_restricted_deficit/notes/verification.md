# Verification

The full result concerns actual finite sets of integers and arbitrary finite sets of ordered pairs, not a model relaxation. The formalized maximum is an `IsGreatest` member of the feasible difference cardinalities. The mathematical proof and all domain restrictions were independently checked; exact finite diagnostic tests are supplementary, not the proof.

## Lean

The pinned repository toolchain Lean 4.36.0 and exact Mathlib revision were used. The initial 12-module arbitrary-pair development passed cold compilation and all 261 owned-declaration audits. The expanded 18-module development (including the six most-represented-fiber modules) passed the final full repository-layout build and a fresh cold compilation of all 18 modules, excluding existing project proof artifacts, with warnings as errors. The final full audit covered all 437 owned declarations and returned only the standard axioms `propext`, `Classical.choice`, and `Quot.sound`.

- ReflectionDefects: actual reflection domains and difference fibers, subset/union cardinalities, translation defect triangle inequality, sum and overlap deficits, positivity, actual restricted graph inclusion and injective shift-pair counting.
- ParityRelations: short integral relation span in the finite binary vector space, basis lift, exact coordinate parity collisions, direct zero-length case.
- ManyShifts: dimension lower bound in the binary quotient, independent coordinate images, repeated halving of nonzero relations and injective translate boxes.
- UpperArithmetic, UpperAssembly, Upper, UpperReal: explicit floor bounds, global cardinality estimate, enumeration of actual restricted sumset, application of the proved parity theorem, integer-power and real-power conversion.
- BoxConstruction, BoxReal: actual finite integer encoding, binary-center disjoint differences, cardinalities, arbitrary padding, exact floor root and real-power bound.
- Headline, CeilLog, main: literal graph-restricted upper theorem, sharp two-sided statement, actual `Nat.clog`, and existence of an actual finite maximum.

Principal declarations: `FreimanRestricted.freiman_upper_integer`, `FreimanRestricted.freiman_upper_real`, `FreimanRestricted.freiman_sharp_deficit`, `FreimanRestricted.freiman_upper_clog`, `FreimanRestricted.freiman_sharp_deficit_clog`, and `FreimanRestricted.freiman_optimum_clog`. Both headline theorems (`freiman_sharp_deficit_clog` and `freiman_optimum_clog`) have no unproved hypotheses beyond their stated cardinality and feasibility conditions. Exact-head GitHub Actions CI remains a separate release gate.

Reproduce from repository root:

```sh
lake build problems.freiman_restricted_deficit.lean.main
lake env python3 problems/freiman_restricted_deficit/scripts/check.py
lake env lean -DwarningAsError=true problems/freiman_restricted_deficit/scripts/audit.lean
python3 problems/freiman_restricted_deficit/scripts/verify_exact.py
python3 problems/freiman_restricted_deficit/scripts/verify_independent.py
python3 problems/freiman_restricted_deficit/scripts/verify_popular.py
```

## Supplemental exact checks

The first checker passed 49,953 reflection/upper-bound cases, 480 short-relation/parity/injective-box cases, 130 radix lower cases and three negative controls. A separately implemented checker passed 3,504 reflection families, 8,566 midpoint overlap bounds, 10,512 translation defect checks, 600 parity families (1,232 exact lifts, 323 collision witnesses and 500 injective short boxes), 232 lower boxes with 71,960 differences, 224 exact real-power-equivalent tests and three negative controls. Small direct applications of the universal upper bound have trivial short-relation length; both checkers separately exercise nontrivial short relations and injectivity. See [independent audit](independent-audit.md).

The literature and public solution-store checks are separately documented in [priority.md](priority.md); no absolute priority is claimed.

## Most-represented-fiber extension

Six added modules (PopularInterval, PopularBox, PopularDiff, PopularPadding, PopularMain, PopularTie) formalize the ordered representation counts, top-fiber choice including ties, punctured interval construction, disjoint differences, sparse padding, and existence of the actual optimum with uniform sharp bounds. The principal declarations are FreimanRestricted.Popular.freiman_stanchescu_popular_optimum and FreimanRestricted.Popular.popular_box_all_ties. See [the detailed additional verification](popular-verification.md) and [independent audit](popular-independent-audit.md).

The new exact checker passed 98 intervals, 10 integer boxes, 611 top-fiber subsets, 50 padding steps and 66,198 exact arithmetic examples. The independent enumeration passed 15 boxes, 60 padded configurations, 5,460 maximal-fiber selections and 1,400 ordered difference-fiber pairs. The 2011 four-center planar optimum is credited in both manuscripts: no novelty is claimed for m≤4.

## Final manuscripts

Both manuscripts were compiled twice cleanly. The exact final five-page revised original and four-page companion were freshly rendered and individually inspected by the integration reviewer, manuscript agent, and independent mathematical reviewer. All proof, scope, source, citation, layout and formal statement correspondence checks passed.

- Original TeX SHA-256: ecc27462a32518eac01e3fb5b64ada963a3b448459b3aea7cf6279af4e3c8c00
- Original PDF SHA-256: c89e12064f30243e113456f725e4f2635e612312e266ead934d41f0290fbe4ad
- Companion TeX SHA-256: 24c54092f014db44ead1c7d4b39c687ce9f75f3daac29a0c5a47395988fc2ce0
- Companion PDF SHA-256: 599597db44b532971d8ec478b2c7246de6511b5abbf2f9d928e9bc40c01b4756
