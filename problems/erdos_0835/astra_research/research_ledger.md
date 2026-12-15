# Research ledger: further results and barriers

This ledger records the scope of additional Astra investigations. It is not a substitute for the underlying proof or certificate. Unless explicitly linked as a written proof, treat numerical values and claims below as leads to verify, not as citable results. None changes the status of Erdős #835.

## Quotients and monodromy

For the folded $k=16$ model, the intermediate-block analysis uses sizes $31c$, where $c$ divides $570285$. Additional work excludes one candidate $c=435$ in that model, leaving a recorded lower threshold $13547$ on non-singleton intermediate block size. The separate quotient computation checks nontrivial regular and three-sheet quotients of its specified cover by a 17-adic projector; it is not an exclusion of primitive monodromy. A second approach reconstructs unordered folded pairs from directed hole data, with orientation switching as a separate ambiguity. That reconstruction does not generate a pair of Steiner systems.

## Constructive approaches

- **Odd-tail and adjacent-center gluing:** detailed proofs are linked from the index. They require proper precursor labels. For even half-size, a one-center flag calculation reduces the conditional $k=16$ final search to fewer than $17^{31429}$ possibilities, but the unknown proper radius-seven prefix remains the main obstacle. The tighter flag count was checked by its author and is not included as an independently audited theorem here.
- **Short relabelings:** the [balanced-cut proof](three_site_relabelings.md) shows a provable limitation for relabelings of one Steiner class on at most three sites. It says nothing about nonlocal relabelings, arbitrary trades, or existence of another class.
- **Signed-cut rounding:** exact finite controls showed that certain affine integer, degree-two splitting tests do not reject even known impossible parameters. A separate signed-cut argument studies a gap *above* zero, not an obstruction to zero. The hypothesized cut within 34 of the $k=16$ target has not been found.
- **Symmetry-restricted derived searches:** circular starters, derived Steiner quadruple systems and searches with added symmetries address necessary subproblems only. Search exhaustion is meaningful only for the added restrictions actually encoded. In particular $LS(4,5,p+4)$ is only a necessary condition after deriving from $k=p-1$, not a reversible reduction.

## Algebra and moment methods

- In characteristic two, the exact-degree and rank constraints apply to specific algebraic representations. An obstruction to a near-MDS representation does not rule out nonrepresentable Steiner classes. Short exchanges and folded cross-shift counts are possible sources of necessary equations, not existence proofs.
- Power-sum identities classify several local multiset patterns over a prime field. A local rainbow condition does not force the entire assignment to be rainbow by any argument established here. An algebraic descent classification and cubic moment propagation were explored; no all-parameter contradiction was obtained.
- The two-site calculations give obstructions **to the method**: the tested averaged real conditions can have feasible models, even with no full coloring at control parameters. Pointwise real interpolation and integral signed extension are different constructions. Do not combine them into a single integer-valued isometry without proof.
- Signed seven-site tables and an aggregate positive-semidefinite Gram calculation were checked in their respective settings. Signed integers do not imply nonnegativity; aggregate positivity does not establish a positive mixed-label split, and that split would still not be a coloring. Numerical solver outputs alone are not certified exclusions.

## Orientation and cross-palette work

- Binary spin-support estimates bound the spread of orientations that can occur in classes of a hypothetical solution. The coding corollary adds the stronger hypothesis of a self-dual-code coset. Equality examples in that family do not classify arbitrary colorings.
- The cross-palette connectivity experiments prove or test restrictions under hypotheses of several mutually disjoint systems. A connected subunion is not a contradiction. Similarly a site-recovery or sign-cut characterization identifies some necessary structure without showing it incompatible with the coloring.
- The pair-perpendicular array viewpoint gives a possible common language for local Latin squares and neighbor labels. Its sign identities and low-order feasibility controls have not led to a global obstruction.

## Stopping decisions

Do not repeat full enumerations at $k=4$ and $k=6$ as new results, confuse a bound for one construction family with an exclusion, or optimize a final-layer search before constructing predecessor data. The open targets are a full construction at any admissible $k>2$ and an obstruction that applies without symmetry assumptions to every candidate.
