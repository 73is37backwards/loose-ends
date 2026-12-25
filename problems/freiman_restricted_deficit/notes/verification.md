# Verification

The full result concerns actual finite sets of integers and arbitrary finite sets of ordered pairs, not a model relaxation. The formalized maximum is an `IsGreatest` member of the feasible difference cardinalities. The mathematical proof and all domain restrictions were independently checked; exact finite diagnostic tests are supplementary, not the proof.

## Lean

The pinned repository toolchain Lean 4.36.0 and exact Mathlib revision were used. All 12 final repository-layout modules built; a fresh cold compilation of all 12 modules, excluding existing project proof artifacts, passed with warnings as errors. A full audit of all 261 owned declarations across those modules returned only the standard axioms `propext`, `Classical.choice`, and `Quot.sound`.

- ReflectionDefects: actual reflection domains and difference fibers, subset/union cardinalities, translation defect triangle inequality, sum and overlap deficits, positivity, actual restricted graph inclusion and injective shift-pair counting.
- ParityRelations: short integral relation span in the finite binary vector space, basis lift, exact coordinate parity collisions, direct zero-length case.
- ManyShifts: dimension lower bound in the binary quotient, independent coordinate images, repeated halving of nonzero relations and injective translate boxes.
- UpperArithmetic, UpperAssembly, Upper, UpperReal: explicit floor bounds, global cardinality estimate, enumeration of actual restricted sumset, application of the proved parity theorem, integer-power and real-power conversion.
- BoxConstruction, BoxReal: actual finite integer encoding, binary-center disjoint differences, cardinalities, arbitrary padding, exact floor root and real-power bound.
- Headline, CeilLog, main: literal graph-restricted upper theorem, sharp two-sided statement, actual `Nat.clog`, and existence of an actual finite maximum.

Principal declarations: `FreimanRestricted.freiman_upper_integer`, `FreimanRestricted.freiman_upper_real`, `FreimanRestricted.freiman_sharp_deficit`, `FreimanRestricted.freiman_upper_clog`, `FreimanRestricted.freiman_sharp_deficit_clog`, and `FreimanRestricted.freiman_optimum_clog`. The final theorem has no unproved hypotheses beyond its stated cardinality and feasibility conditions. Exact-head GitHub Actions CI remains a separate release gate.

Reproduce from repository root:

```sh
lake build problems.freiman_restricted_deficit.lean.main
lake env python3 problems/freiman_restricted_deficit/scripts/check.py
lake env lean -DwarningAsError=true problems/freiman_restricted_deficit/scripts/audit.lean
python3 problems/freiman_restricted_deficit/scripts/verify_exact.py
python3 problems/freiman_restricted_deficit/scripts/verify_independent.py
```

## Supplemental exact checks

The first checker passed 49,953 reflection/upper-bound cases, 480 short-relation/parity/injective-box cases, 130 radix lower cases and three negative controls. A separately implemented checker passed 3,504 reflection families, 8,566 midpoint overlap bounds, 10,512 translation defect checks, 600 parity families (1,232 exact lifts, 323 collision witnesses and 500 injective short boxes), 232 lower boxes with 71,960 differences, 224 exact real-power-equivalent tests and three negative controls. Small direct applications of the universal upper bound have trivial short-relation length; both checkers separately exercise nontrivial short relations and injectivity. See [independent audit](independent-audit.md).

The literature and public solution-store checks are separately documented in [priority.md](priority.md); no absolute priority is claimed.

## Final manuscript

Five pages, compiled twice cleanly. The exact final pages were visually inspected by the integration reviewer and manuscript agent; no clipping or layout issues were found. Frozen TeX SHA-256: c1645415c06ef999dbf1184fc557af4e85797fb47e6f1bb8ad3192027bda7d91. Frozen PDF SHA-256: 6a03e4e111624fbd8d2447fc610379f652b4c7752bf6c2a93c5e00c291d5113f.

Independent final manuscript audit: all five pages of the exact hash pair above were freshly rendered and individually checked. The proof, statement correspondence, citation and editorial corrections, parameter limits, references and layout passed; no unresolved issue was reported.
