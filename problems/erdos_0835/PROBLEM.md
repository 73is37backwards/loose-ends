# Erdős #835: verification record

[Statement](https://www.erdosproblems.com/835) · [Archived paper on symmetries](https://github.com/73is37backwards/loose-ends/blob/fe60fc6a7b565488b662e4ff084632d71a43ce5a/problems/erdos_0835/symmetries.pdf) · [Prior work](notes/prior_work.md#prior-and-independent-work)

Does there exist a natural number k > 2 and a map from the k-subsets of a 2k-set to k+1 colors such that every (k+1)-set contains a k-set of every color? The target in Lean is `∃ k : ℕ, 2 < k ∧ Erdos835.Property k`. This remains open.

## Repair and distance

Follow-up on 12 December 2026, from revision 1c5e488. The target remains the statement above. No new k is decided. The studies below use all vertices and impose no permutation symmetry.

**[CHECKED IN LEAN]** In the namespace Erdos835, the following declarations were checked against the pinned Mathlib. Their full types are in the linked modules.

| Source | What is proved |
|---|---|
| [exceptional](lean/exceptional.lean) | For $k\ge32$ and $2k$ points, arbitrary integer weights with down sums one have either no exceptional entries or at least $2^{\lfloor k/32\rfloor}$ of them. The second conclusion of [the paper (archived)](https://github.com/73is37backwards/loose-ends/blob/fe60fc6a7b565488b662e4ff084632d71a43ce5a/problems/erdos_0835/stability.pdf) on signed colorings is checked as Exceptional.signed_to_property. It concludes the original Property k given Signed k w and fewer than the threshold number of vertices carrying any negative coordinate. |
| [projection](lean/projection.lean) | Projection.exponential takes a local propagation rule as a hypothesis. The proof of Exceptional.exponential discharges that hypothesis using the integer equations. |
| [shortening](lean/shortening.lean) | For even $k\ge2$ and distinct omitted points, Property k is equivalent to the existence of a proper coloring of the remaining $(k-1)$-sets using $k+1$ colors. |
| [leave](lean/leave.lean) | A nonempty divisible family of fewer than $k(k-1)$ faces contains a boundary. A packing of deficiency below $k-1$ extends at admissible orders. Specializations cover 1,194 quintuples on 21 points and 35,357,656 blocks at k = 16. |
| [trade](lean/trade.lean) | For two distinct full systems at k = 16 or 18 on the same ordered point type, at least 66,368 or 360,504 blocks respectively of the first are missing from the second. The general estimate takes an explicit arithmetic bound on transversal counts. |

**[PENDING]** Independent review of both papers. The reconstruction, the exponential repair theorem, the exact finite repair costs, the classification of maximal packings, uniqueness of the shortened extension, the polynomial factor in the distance theorem and the trade-spectrum refinement at 16 have written proofs. They are outside the Lean claims. A target for further formalization is to represent a partial coloring by a function on the k-sets valued in Option (Fin (k+1)), require distinct colors for adjacent assigned vertices, count the empty values as m and require at most m / 2000 disagreements on the assigned domain when $k\ge65536$ and $m^{1024}\le2^k$. This bound is a sufficient condition for the existence problem. We have no construction meeting it.

### Audit of statements

- Local definitions include Exceptional.up, down, q, exceptions, Signed and negatives, Projection.Propagates, Shortening.Proper, Leave.through, Divisible, Filled, Packing and uncovered, as well as the existing Property, IsSteiner and sng. Weights outside the relevant layers do not enter the equations. Signed requires both the face sums for every coordinate and the vertex sums. The bound counts distinct vertices, independent of how many coordinates are negative. The lower bound on exceptional entries needs only the face equations. The signed solution used for the nonvacuity discussion follows from the integral design theorem in the literature. This existence argument is separate from Lean.
- Integer division k/32 is the intended floor and k is at least 32. The r−1 layer in Exceptional.identity is explicitly replaced by zero at r = 0. In Projection.reach the decreasing natural measure is bounded by the terminal sizes. The ratio estimate subtracts a number no larger than either size. In the leave results $k\ge2$, a face has size $k-1$, the divisibility test uses $j<k$, and the packing bound is stated before division. In Trade.distance the exponent $k/2-1$ uses even $k\ge4$. The finite caps use exact rational arithmetic with binomials checked by kernel reduction. The shortened graph removes two distinct points.
- The existence of two full systems at the open orders is unknown. A theorem about two such systems could have no instances. The sharp costs and the counts per full system require existence too. The shortened equivalence asserts no existence on either side. At prime k+1 integral designs need not be ordinary designs. Checking signed equations alone cannot decide the problem.
- The exact error thresholds for the repair theorem are in [repair.tex](repair.tex). For the exponential theorem the two quantities in the proof at $k=65536$, $b=2^{64}$ are $R=1568$ and $\lfloor k/32\rfloor=2048$. The median construction bounds all intermediate norms. The final support argument separately forces the right layer and the face sums, before applying the Lean-checked exception theorem.

### Tests and failed variants

**[CHECKED IN PYTHON]** These are small tests of proof steps. The only search dependency beyond Python is z3-solver for check_completion.py. No evolutionary optimizer was used. Reproduce from the repository root with assertions enabled.

~~~sh
python3 problems/erdos_0835/scripts/check_completion.py
python3 problems/erdos_0835/scripts/check_distance.py
python3 problems/erdos_0835/scripts/check_shortening.py
python3 problems/erdos_0835/scripts/check_stability.py
lake build
lake env lean .github/axioms.lean
tectonic -C problems/erdos_0835/repair.tex
~~~

- Signed leaves with one fixed negative face through the equality threshold gave 6, 24, 0, 24 solutions for $(k,n)=(3,5),(3,6),(4,6),(4,7)$. Exhausted 792 single exchanges in the Witt system on 12 points. Fixing one nonblock gave 15, 120 and 626 pairs at deficiencies 8, 9 and 10. A constructed large set of Steiner triple systems on nine points passed all 3,570 single and double deletions. A recoloring with three blanks defeats extension without changes. Numerical inequalities were checked for $16\le k\le500$.
- Tested 2, 29 and 6 differences at k = 2, 4 and 6. Replacing base two by three in the row estimate fails. Raising the nonsingleton row bound to five also fails. Tested 200 ordered pairs of omitted points across three systems. The parity step passes for the odd palettes tested through 99 and fails for an explicit even palette of size four.
- Of 59,049 ternary rows on the pairs of five points, 26 had only Boolean up sums. At four points 33 counterexamples to the implication were found. There were 96 signed perturbations on eight points with exception counts 0, 4, 6, 10, 12 and 16 and 1,056 occurrences of the two-step case. Checked 6,561 median examples and 40 seeded reconstructions on 8 or 12 points. The even and odd halves of the four-cube have equal proper moments, so tied medians can give ambiguity. Fixed an initial submask enumeration error before the successful run.
- A direct contraction estimate for arbitrary down maps loses a factor of the rank. An earlier recursive lift had 33 failures of a proposed factor-four squared norm saving in 60 small trials without a size restriction. A rotation bound for that approach deteriorated with the difference between ambient size and twice the rank. The final construction uses cube marginals instead. Counting the two successor levels separately loses a binomial factor at each iteration. Keeping the same test set throughout avoids that loss. Earlier search timeouts and local feasibility tests give no exclusions.
- The lab OEIS searches found the familiar pronic numbers A002378 for the leave threshold. Searches for the sampled transversal caps and for the earlier two-step recurrence gave no exact match. These checks do not establish priority. See [the literature notes](notes/prior_work.md#additional-search-for-repair-and-distance).

The full build completed with 8,013 jobs. Every declaration listed in `.github/axioms.lean` at the time of that build gave only propext, Classical.choice and Quot.sound. The lab Lean audit approved all five new files. The pre-existing Palomar challenge templates have placeholders outside these modules. Both PDFs were compiled with Tectonic from the local cache and inspected as page images.

## What changed from 1202451

**[CHECKED IN LEAN]** The matching identity and complement method already existed. Pairing the two fixed points of an involution changes the conclusion. A transversal meets its image exactly once, which is forbidden. An invariant design would contain every union of pairs. These two demands contradict the identity. The proof applies to a single design even if it cannot be extended to a coloring.

| Declaration in Erdos835 | Inputs and conclusion |
|---|---|
| `steiner_no_two_fixed` | Even k ≥ 4, a linearly ordered finite point type of size 2k, one S(k−1,k,2k), a permutation squaring to the identity that takes blocks to blocks. Its fixed set cannot have size two. An arbitrary finite set can be labeled in order. |
| `steiner_transversal` | For k ≥ 4 divisible by four, every perfect matching has a transversal in every such design. |
| `involution_fpf_even` | For even k ≥ 6, a coloring with the stated property, a point permutation and a compatible color map. If the permutation squares to the identity and is nonidentity, it fixes no point. The earlier theorem `fpf_involution_fixes_colors` then applies. |
| `symmetry_odd_order_mod_four` | For k ≥ 6 divisible by four, if the symmetry raised to 2m is the identity, its mth power already is. |
| `no_involution_normalizing_even` | For even k ≥ 6 and prime k+1, an involutory symmetry cannot normalize a point subgroup of order k+1. |
| `fixed_points_property` | Adjoin an invariant set of moved points of size k−s. If 1 ≤ s < e, with e fixed points, the fixed points support P(s). |
| `minimal_fixed_bound` | Given an even solution k ≥ 6 and no smaller solution above 2, the number e fixed by a symmetry of prime order p satisfies e ≤ p and, if even, e ≤ 4. |
| `orbit_descent`, `seven_fixed_descent` | For k = qm, q prime, m ≥ 1, all point orbits of size q, m+1 fixed colors and nonzero extension residue, obtain P(m). In particular a symmetry of twelve triples fixing seven colors at k = 18 implies P(6). The contradiction uses Kramer–Mesner externally. |

**[PENDING]** Independent review and Lean verification of the full group argument in the paper. It gives |G| ≤ k² at the least solution, and a separate bound of 21 at k = 16. The least-solution assumption is essential to the proof of the first bound. No existence of a coloring is asserted. All labeled copies counted by orbit-stabilizer can be isomorphic. The full problem includes colorings with trivial point symmetry.

## Exploration and attempts to break the argument

**[CHECKED IN PYTHON]** Run the scripts below with assertions enabled. Both use only the standard library. The first builds the designs and checks the Steiner property by deleting one point at a time. Here T counts transversals, I counts unions of pairs.

| k | Matchings | Observed (T,I) | Design involutions with exactly two fixed points |
|---|---:|---|---:|
| 2 | 3 | (0,2), (2,0) | 2 |
| 4 | 105 | (2,0), (4,2), (8,6) | 0 |
| 6 | 10395 | (0,12), (8,4), (12,0) | 0 |

- The matching count would give T = 15968 for the completed involution at k = 16. The graph argument forces T = 0. For k+1 prime beginning at k = 2 the forced values are 0, 8, −8, −136, 1168, 15968, −32264. The lab OEIS lookup returned no exact match. This does not establish priority.
- The linear equation comes from summing centered incidence weights over sets with the same number of singleton pairs. Complementation turns intersection one into adjacency. Orbit counting mod q on the incidence fibers gives the descent. These three tests use exact arithmetic. No evolutionary optimizer or numerical confidence threshold enters the proofs.
- The claim that every matching has a transversal for all even k fails at k = 6. The claim that an involution never has two fixed points fails at k = 2. Reversing the sign in the matching identity fails on each of the three designs. The small test is exhaustive over matchings of the specified designs only.
- The stronger inequality e < p cannot be inferred from the prime-order arithmetic. At k = 18, eleven 3-cycles leave three points. A separate local Z3 test on triples of nine labels with pair counts 1 or 4 was feasible. This relaxation supplied no proof and is not required for reproduction.
- The numerical tests cover the prime table at 16, fixed-point arithmetic through k = 500, and field degrees 1 through 100 for odd primes through 101. The affine check exhausts all translation vectors for cyclic shifts in dimensions 3 and 5 over the corresponding prime fields. Without the bound on the 2-part, degree 8 would also pass the prime-cycle arithmetic. Degree 4 leads to n = 108 and fails the design count.

## Proof audit

The point stabilizer H in Section 4 has odd order. The proof splits according to the largest orbit size L of a normal prime-power subgroup. The nonregular case uses the normalizer of the point stabilizer inside that subgroup. In the regular case one must allow the field automorphism to have the defining characteristic as its order. Counting fixed lifts using coprimality in that case would be invalid. The single Jordan block and the affine calculation handle it separately. The nonsolvable argument bounds the normal odd-order subgroup and its quotient separately. Freeness of two commuting subgroups alone need not imply freeness of their product.

The local definitions `Property`, `colExt`, `ExtInj`, `IsSymm`, `IsSteiner` and `sng` are project definitions, not Mathlib primitives. The definition of `Property` follows formal-conjectures. The auxiliary extension `colExt` is used on sets proved to have size k. The natural-number expressions k−1, k/2−1 and q−1 are guarded by k ≥ 4, evenness and primality respectively in the applications. For a set T of size < k the denominator k−|T| is positive, and `IsSteiner.blocks_through` proves exact divisibility before division. Complement cardinalities are bounded by the ambient size. The mod-three argument handles the floor in the binomial formula. No new axiom or assumed coloring is used to prove existence.

## Reproduction from the repository root

```sh
python3 problems/erdos_0835/scripts/completed_matching.py
python3 problems/erdos_0835/scripts/stabilizer_checks.py
lake build
lake env lean .github/axioms.lean
```

Lean 4.36.0, Mathlib as pinned. The build finished and every declaration listed in `.github/axioms.lean` on the combined branch printed only propext, Classical.choice and Quot.sound. The lab's lean_audit.py approved prime_order, pair_count, transversal, minimal and orbit_descent. The first two rely on the central axioms file. The pre-existing Palomar challenge templates have placeholders outside these proofs. The PDF was built with Tectonic from the local cache and reviewed as page images. The draft pull request includes the paper.

**[READY TO FORMALIZE]** The remaining group-theoretic parts are written out in Sections 3–6. The hardest external dependencies are Feit–Thompson and Gorenstein–Walter. The status applies to the partial results only.
