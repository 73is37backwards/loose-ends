# Verification and release record

## 0. Candidate filter — pass

Problem 8 asks for a universal upper estimate in dimension at least three. The new argument proves the entire estimate in every dimension at least four, and refutes it by a single connected Euclidean domain in dimension three for all real exponents at least $2^{640}$. It resolves the yes/no question in the source and establishes the full positive higher-dimensional range. The lower-dimensional intermediate range is not claimed. This is a substantial advance over the bounded-exponent result of Yessirkegenov, not a routine finite computation.

## 1. Source and priority — pass with stated search limits

The author's 2026 book, p. 306, (7.13), and p. 308, Problem 8, were checked directly. The definitions and quantifiers are matched by the source constant: frontier distance, Euclidean gradient, all nonzero compactly supported C¹ tests, a proper domain, and real p at least one. The positive theorem allows even disconnected open sets, a stronger scope than the source. The negative theorem has one nonempty proper path-connected open set for every stated p.

The 2021 survey was not retrievable directly; the author's subsequent book restates the exact question, and the 22 December 2026 preprint of Yessirkegenov, Corollary 6.6 and Remark 6.7, identifies the remaining exponent range. The initial and final dated searches, close matches and limitations are in [priority.md](priority.md). The moving-radius average and deformation method has prior antecedents in Yessirkegenov and Chu–Miller–Walkington–Wang. The new point is the elementary logarithmic profile for the higher dimensions and the strict spherical-cap shortcut combined with literal rational fractal branching in dimension three. No absolute novelty claim is made.

## 2. Mathematical review — pass

Independent reviewers reconstructed the positive distance-profile derivative, radial and boundary cutoffs, p=1 case, compact smoothing, and source-form definition. For the effective negative construction, separate adversarial reviews checked the rational normal net and chamber clearance, weighted area gain, fixed lattice and disjoint prisms, periodic ancestor clearance, near/far covering paths, explicit packing and overlap, weighted smoothing and path transport, Gibbs contraction, and final strict coefficient. Repairs included the bottom horizontal spherical facet versus the flat top, correct nearest actual complement point and detour confinement, the exact upper bound on log Z, and D+1/D+3 radius slack. All are incorporated in the [proof](proof.md).

The final source-to-formalization crosswalk was separately reviewed. The actual weighted quotient, normal family, fixed literal retained sites, child endpoints and cost labels, global domain, anchor reindexing, source test class and source infimum agree. The final statement assumes no geometric or analytic certificate. Earlier contour arguments have not been mixed into this proof; the formal area certificate uses finite annular/projected-area bounds with explicit loss, rather than assuming a spherical surface-area formula.

## 3. Formal evidence — pinned Lean

Headline declarations in the relocated repository module:

- AvkhadievHardyProblem8.problem8_dimensions_ge_four: the source universal upper bound with $n\ge4$, every $p\ge1$.
- AvkhadievHardyProblem8.problem8_effective_counterexample: one nonempty proper open path-connected set in dimension three with the exact source lower bound for all $p\ge2^{640}$.
- AvkhadievHardyProblem8.problem8_universal_false: the source universal assertion for $n\ge3$ is false.

No external mathematical premise is used by these statements. The classical sharpness example for $n\ge4$ is given as a written argument rather than a new headline Lean theorem.

The unrelocated exact 82-module dependency closure of both source theorems was independently compiled from an empty output directory with Lean 4.36.0 (commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9), Mathlib v4.36.0 and warningAsError. This produced 803 standard-only explicit declaration audits. A separate complete audit traversed all 2,098 owned declarations (including 1,628 theorem declarations), checked that none was unsafe, and found only propext, Classical.choice and Quot.sound or no axioms. The negative control removed propext from the allowlist without changing any proof; the audit correctly rejected a declaration which used it. The imported modules are then mechanically relocated and namespaced for the repository; the relocated files must pass the actual repository build and the [all-declaration audit](../scripts/audit.lean). Those results are recorded below before release.

## 4. Written proof and publication policy

The [complete written proof](proof.md) states the exact same quantifiers, exponent threshold and source quotient as Lean and distinguishes the classical sharpness example and unresolved intermediate dimension-three range. It credits the earlier averaging method and contains no signed author line or paper. The separate private PDF draft was recompiled and visually inspected; it is not part of this unsigned result. The public artifact is the Markdown proof and formal development.

### Relocated result (28 December 2026)

- PASS: the integrated 83-module target compiled with 7,649 Lake jobs. The three headline declarations were checked and have precisely the standard axioms.
- PASS: on the latest main base (9076ae0c418c068df6aed7a87d6968b6651fdea8), the target build and full [audit](../scripts/audit.lean) replayed successfully; the audit traversed 2,105 owned declarations, including 1,634 theorem declarations, and detected no nonstandard axiom or unsafe declaration.
- PASS: all 83 sources match [lean-sources.sha256](lean-sources.sha256) (run sha256sum --strict -c from the repository root). The relocation changed module names, headers, imports and outer namespace only, with two elaboration repairs: an exact Icc/uIcc conversion in HardyObstacleDetour and explicit unfolding of the four rational rim normal coordinates in HardyAnchorGeometry. No theorem statement or mathematical inference changed.
- PASS: the independently checked headline declarations use the actual quotient and test class, not an abstraction or a conditional geometric premise.
- Not applicable: no external solver or unverified numerical computation. The finite arithmetic and geometric inequalities in the result are kernel-checked.

Reproduce from the repository root: lake build problems.avkhadiev_hardy_problem8.lean.main, then python3 problems/avkhadiev_hardy_problem8/scripts/check.py. The main repository CI additionally audits the three headline declarations. No merge is proposed without the required CI on the exact PR head.

## 5. Repository checks and CI

- PASS: exact new Lean module target and full owned-declaration audit were rerun after final whitespace-only cleanup. All source hashes were regenerated.
- PASS: site/add.py and site/test.py quick, including index consistency, source-line dependencies and the proof navigator. The generated tree has three headline roots and stays below the repository's compressed-size limit. The site source contains only the tracked index entries and exact thread corrections.
- Local published-site screenshot validation could not run because no runnable Chromium/Chrome binary was available in this environment. It is not marked passed. The PR's required website/Lean CI must pass before this is ready to merge.
