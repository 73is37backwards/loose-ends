# Verification record

References to this result's paper (its sections, lemmas and theorem numbers) are to the archived version: [paper.pdf](https://github.com/73is37backwards/loose-ends/blob/fe60fc6a7b565488b662e4ff084632d71a43ce5a/problems/nathanson_rminimal_bases/paper.pdf).

## Scope and priority

- Original: Melvyn B. Nathanson, *Problems in Additive Number Theory, III: Thematic Seminars at the Centre de Recerca Matemàtica*, [arXiv:0807.2073v1](https://arxiv.org/pdf/0807.2073v1), 14 July 2008, p. 10, Definition 13 and Problem 20. The result is a full affirmative solution for every h ≥ 3, r ≥ 2; the deletion criterion includes infinite subsets and repetitions in representations are allowed.
- Closest earlier work: Erdős–Nathanson, [*Oscillations of bases for the natural numbers*](https://doi.org/10.1090/S0002-9939-1975-0384739-8) (1975), Theorem 1, order two; [*Bases and nonbases of square-free integers*](https://www.theoryofnumbers.com/melnathanson/pdfs/nath1979-36.pdf) (1979), Theorem 2, order two; [*Minimal asymptotic bases with prescribed densities*](https://renyi.hu/~p_erdos/1988-16.pdf) (1988), Theorem 1, ordinary minimality and the subtraction-of-sums method; [Chen–Yang](https://arxiv.org/abs/2609.08706v1) (2026), ordinary minimality with prescribed density. [Chen–Ding–Zhang](https://arxiv.org/abs/2612.10868v1) (2026) address bounded discrepancy for ordinary minimality, a distinct question.
- The construction attains density 1/h. The upper bound for ordinary minimal asymptotic bases is [Nathanson–Sárközy](https://doi.org/10.1090/S0002-9939-1989-0973836-1) (1989), Theorem 3, p. 33; deleting r−1 elements reduces an r-minimal basis to an ordinary minimal one without changing density. This external optimality bound is cited in the corollary; it is not part of the novel Lean formalization.
- Exact phrase, equivalent-reformulation, primary literature, recent preprint and current registry searches (including aiXiv, Hexagon, ProofXiv, Palomar, Left to Solve, and GitHub pull requests irrespective of state) identified no prior solution of the higher-order r ≥ 2 question. This is a bounded search, not an absolute priority guarantee.

## Mathematical review

The entire proof was independently reconstructed and adversarially reviewed, including repetitions, separated level constants, mixed selected subsets from both residue classes, uniqueness of the prescribed representations and retained complements, future-stage protection, all residue classes, sparse deletion bounds at every cutoff, recurrence of each actual r-element subset, and arbitrary infinite deletions. The final manuscript revision uses the explicit radix and protection bounds of the Lean construction; those inequalities and the statement-to-formalization correspondence were separately rechecked. No unresolved mathematical objection remains.

## Formal verification

The theorem `NathansonRMinimal.nathanson_problem20` in [Main.lean](lean/Main.lean) gives for h ≥ 3 and r ≥ 2 a set A of natural numbers with `AsymptoticBasis h A`, `rMinimal h r A`, and the ordinary density limit 1/h. The definition of `HasSumRep` uses a multiset of cardinality h and sum n, with every member in A, allowing repetitions. The definition of `rMinimal` quantifies over every subset of A and uses extended cardinality, including infinity. Prefix counts include zero and divide by n+1; this is equivalent to the usual natural density.

| Manuscript | Lean |
| :--- | :--- |
| Lemma 2: level separation | Tags, LevelCore, LevelBounds, LocalSep, Anchor |
| Lemma 3: finite witness, all representations and protection | WitnessUnique, Complements, WitnessGroups, WitnessExtension, Chain, QBridge |
| Lemma 4: translated anchor collision bound | Collision, AnchorCollision, LocalGood |
| Stage scheduling and sparse quotient/deletion sets | Schedule, Stage, Chain, ChainSparse, ScheduledWitness |
| Robust coverage across every residue | TwoSum, Coverage, AnchorHigh, SplitSelection, RobustAssembly, ChainCoverage |
| Theorem 1: full r-minimality, density 1/h | Build, Endpoint, ResidueDensity, Main |

All 32 new repository-qualified modules compile with warnings treated as errors under Lean 4.36 with the pinned Mathlib. The ten audited declarations use only standard Lean axioms (or fewer): propext, Classical.choice and Quot.sound. No new mathematical assumptions, custom axioms, or unproved steps occur in the main theorem. The previously published maximality bound in the corollary is not re-proved in Lean.

## Independent finite checks

From this directory, execute:

```sh
python3 scripts/check.py
python3 scripts/check_independent.py
```

The first finite diagnostic follows the paper's explicit radix and protection choices, tests four sequential witness stages for each of five (h, r) pairs, checks repetitions, preserved witnesses, every translated collision with at least one match, disjoint supports, and controls violating tag injectivity or anchor disjointness. It covers up to 178,365 distinct k-sums in its largest fixture.

A separate implementation checks 12 stages for h=3,4 and r=2,3, with all-C, all-B and mixed selections; 162,974 nonzero translated-delta cases and 29,184 deletions. The maximum collision count equals r in every tested stage. Negative controls deliberately remove a retained complement, restore a deletion, and violate the anchor-collision condition; all are detected. Both scripts completed successfully. These bounded tests are supplementary, not the proof.
