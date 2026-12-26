# Verification

References to this result's paper (its sections, lemmas and theorem numbers) are to the archived version: [paper.pdf](https://github.com/73is37backwards/loose-ends/blob/fe60fc6a7b565488b662e4ff084632d71a43ce5a/problems/tao_asymmetric_bsg/paper.pdf).

## Source and scope

E. S. Croot III and V. F. Lev, *Open problems in additive combinatorics*, CRM Proc. Lecture Notes 43 (2007), 207–233, [DOI](https://doi.org/10.1090/crmp/043/10), [author's preprint, p. 16, Problem 4.9](https://ecroot.math.gatech.edu/E2S-01-11.pdf#page=16). In [Lev's hosted manuscript](https://math.haifa.ac.il/seva/Papers/Montpr.pdf#page=17) the corresponding problem is on p. 17. The source asks for constants $c,C$ depending only on the edge-density parameter $\delta$ and restricted-sumset factor $K$, with $m\ge n>0$, $|G|\ge\delta mn$, and $|A+_G B|<Km$. It concerns ordinary (not distinct-term restricted) sums of two sets, with restriction only to the given graph.

The counterexample covers every real $0<\delta<1$, $K>1$, and every proposed $c,C>0$, allowing arbitrary subsets of positive relative size on both sides. It strengthens the small restricted-sumset assumption to $A+_G B\subseteq A$. It does not purport to disprove the equal-size theorem or results imposing $O(\sqrt{mn})$ instead of $O(m)$.

## Mathematical review and formal scope

The independent reviewer checked the source statement, construction, signed-digit injection, graph cardinality, exact second moment of zero digits, inequalities, strict inequalities at the thresholds, all subset quantifiers, and the final manuscript. In particular, the equation $\sum_{a\in A}(Lz(a)-b)^2=mb(L-1)$ holds for every chosen index subset, and the quadratic inequality is valid term by term. No unresolved mathematical objection remains.

The Lean development consists of six modules:

- `Digits.lean`: signed-digit uniqueness, encoding injection, cardinalities of the two integer sets, and global injection of exterior pairs.
- `Moment.lean`: exact centered second moment on the finite digit cube.
- `Lower.lean`: deterministic lower bound on exterior pairs using the quadratic inequality.
- `Bridge.lean`: transfer of the exterior-pair count to the actual ordinary sumset of integer subsets.
- `Graph.lean`: graph inclusion, exact cardinality and inclusion of the restricted sums in the first summand.
- `Main.lean`: choice of integer parameters for arbitrary admissible real constants and the unconditional endpoint `CrootBSG.croot_lev_4_9`.

All six exact repository-qualified public modules (`module`, `public import`, `@[expose] public section`) compiled against Lean 4.36 and Mathlib v4.36.0 with `-DwarningAsError=true`, exit 0. An independent import and axiom check of the actual headline endpoint confirmed the full source-equivalent type: nonempty finite integer sets, a finite graph contained in their product, restricted image contained in the larger set, the numerical hypotheses, and the universal strict conclusion for every pair of subsets meeting the given relative-size constraints. It has no additional mathematical premise and uses exactly `propext`, `Classical.choice`, and `Quot.sound`.

## Reproduction and diagnostic tests

Run the repository build and axiom audit, then run:

~~~sh
python3 problems/tao_asymmetric_bsg/scripts/check.py
~~~

The checker uses only the Python standard library. It verifies seven finite cube instances, exact graph and exterior-sum cardinalities, injection, the entire-cube variance identity for every nonempty index subset, and 5,686 pairs of subsets (exhaustive in small instances and deterministic seeded choices in larger ones). It rejects the signed digit-collision mutation with base $L$ instead of $L+1$, and the mutation admitting all zero-digit pairs to the restricted graph. All tests passed. A separate independent checker enumerated 24 cubes with 504 exact variance identities and 4,032 subset inequality checks, also with no failures. These are exact finite diagnostics, not substitutes for the universal Lean proof.

The book DOI and cited exercise/page numbers were checked against the publisher and the primary text.

## Priority screen

Searches on 22 December 2026 covered the exact problem title and number, Tao–Vu's asymmetric Balog–Szemerédi theory, imbalance and unbalanced restricted sumsets, cube/box counterexamples, recent preprints, public proof registries, and all-state PR/fork-inclusive GitHub searches. The closest earlier material is Ruzsa's example, cited in Tao–Vu, *Additive Combinatorics* (2006), [DOI](https://doi.org/10.1017/CBO9780511755149), Exercises 2.6.1 and 2.6.2 (p. 91), concerning an unrestricted sumset/difference-set obstruction and the need for a loss in an approximate-group conclusion. Exercise 6.4.10 (p. 267) assumes the substantially stronger restricted-sumset bound of order $\sqrt{mn}$. These do not state the arbitrary-density counterexample to Problem 4.9 established here. Recent related structural bounds also did not provide the stated result.

No matching earlier resolution was located. This is a bounded priority screen; it is not proof of absolute priority or absence of unindexed work.
