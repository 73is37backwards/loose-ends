# Independent finite sanity checks

References to this result's paper (its sections, lemmas and theorem numbers) are to the archived version: [paper.pdf](https://github.com/73is37backwards/loose-ends/blob/fe60fc6a7b565488b662e4ff084632d71a43ce5a/problems/erdos_0610/paper.pdf).

`verify_finite_fibers.py` uses only Python 3.10+ standard-library integers, bitmasks, `Fraction`, and exhaustive iteration over all labeled simple graphs on 0–5 vertices. Run:

```sh
python3 problems/erdos_0610/scripts/verify_finite_fibers.py
```

Run without Python's `-O` flag so assertions remain enabled. The checker reconstructs maximal cliques independently by enumerating every nonempty subset and testing whether any vertex can be added. Global maximal singleton cliques are discarded; local maximal singleton cliques are retained. For each graph it enumerates all safe sets, every exterior fiber and all local subsets, using the literal definitions in the manuscript. It checks the hereditary family and its minimal forbidden cliques, exact correspondence of local maximal cliques with the condition for including the distinguished vertex, independent profile classes, inclusion of all subsets of each profile class in the permitted family, extension encoding, exact ordered-edge-weight decompositions, and degree double counting. It uses two exact weight choices, `D=3` and `D=5`, and verifies the local low-occupancy bound whenever the weighted average is below the corresponding `t=1` or `t=2`.

Output observed 25 December 2026:

```text
absent_weight_identities: 121418
candidate_encodings: 60709
degree_double_counts: 19797
extension_weight_identities: 206290
exterior_fibers: 22427
graphs: 1100
low_occupancy_cases: 41473
minimal_forbidden_checks: 75999
partition_weight_identities: 44854
present_weight_identities: 74954
profile_classes: 21590
safe_sets: 19797
negative controls: 3 passed
```

The three negative controls detect (i) omitting local singleton maximal cliques, using a single edge; (ii) replacing inclusion-maximal cliques by all cliques or using ordinary edge counts instead of ordered edge counts, using a triangle; and (iii) grouping candidate profiles by their cardinalities rather than exact sets, using the graph obtained by joining a universal vertex to a path on four vertices. In the last example two adjacent candidates have one-element but different profiles.

The graphs are too small for the large-degree hypothesis `t C(t,L) ≤ d`; hence these finite checks are not tests of the asymptotic numerical theorem. They are supplemental sanity checks on the proof's structural and algebraic ingredients. The unconditional bound and uniform eventual quantifiers are established by the Lean development, not numerical extrapolation.
