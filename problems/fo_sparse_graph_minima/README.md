# Sparse minima of first-order graph classes

**Status:** Proved and checked in Lean 4.

A finite first-order sentence in the language of undirected graphs defines a set of finite simple graphs. At order $n$, minimize the number of edges over those graphs, if any exist. There are integers $M>0$, $N\geq 0$ and $B\geq 0$ such that, for each residue modulo $M$, one of the following holds for $n\geq N$:

- Every admissible graph on $n$ vertices has at least $n-B$ edges. This statement includes orders with no admissible graph, and does not assign a finite value to the minimum at those orders.
- Every such order in the residue has an admissible graph and its exact edge minimum $m(n)$ satisfies $r m(n)-(r-1)n=z$ for fixed integers $r\geq 1$ and $z$. These minima also satisfy $m(n)<n-B$.

The cutoff $n-B$ separates the regimes in which many tree components are necessary from those in which they are not. A connected component on $v$ vertices needs at least $v-1$ edges. Only components with exactly $v-1$ edges save an edge relative to $v$. In a fixed logical profile, a repeatable such component of smallest size $r$ can be added without changing admissibility. Its addition also preserves the integer charge $r e-(r-1)v$. A minimum-charge representative can therefore be enlarged in increments of $r$; a finite comparison over profiles gives the result.

## Finite-family saturation

For each fixed finite family of forbidden simple graphs, both conditions of ordinary (non-induced) saturation can be expressed by one sentence: the original graph contains no injective edge-preserving copy of any forbidden graph, and adding any missing unordered edge (in both orders in the adjacency relation) produces such a copy. The Lean corollary uses those literal saturation conditions, not a placeholder for first-order definability. If each forbidden member has an edge, every order admits a saturated graph: start with the edgeless graph and add edges maximally without creating a forbidden copy.

Asier Calbet and Andrea Freschi, [*The Asymptotic Behaviour of sat(n, ℱ)*](https://doi.org/10.37236/13055), *Electronic Journal of Combinatorics* 33(3), #P3.1 (2026), Theorem 2 and Remark 4, is the relevant antecedent. Theorem 2 gives a sparse affine alternative for quasi-finite families; Remark 4 states the finiteness of the possible slopes in the finite-family case and leaves its proof to a subsequent paper. The result here supplies an independent proof for finite families as a corollary of the first-order statement. Remark 4 was Remark 3 in the initial preprint. No priority claim is made for the finite-family conclusion. Classical composition results and earlier work on periodic cardinality spectra are discussed in the paper. Searches for the weighted sparse edge minimum found no earlier proof in the sources searched; this is not a priority guarantee.

## Formal verification

Run `lake build problems.fo_sparse_graph_minima.lean.main` from the repository root with its pinned Lean and Mathlib versions, then `lake env lean .github/axioms.lean` to inspect the axioms.

- `profiles.lean`: finite profiles, minimizing integer charges, and finite affine comparison (`SparseProfiles.profile_dichotomy`, `SparseProfiles.finite_lower_envelope`).
- `logic.lean`: recursive finite colours and their preservation of first-order formulas under truncated component counts (`FiniteFO.formula_agrees`).
- `graphs.lean`: exact sparse periodicity for first-order-definable graph classes (`FiniteFO.graph_sparse_periodicity`).
- `saturation.lean`: literal missing-edge addition and injective copies (`FiniteFO.denotes_saturation`), compatibility of component and ordinary relation semantics (`FiniteFO.component_semantics`, `FiniteFO.evaluate_union_iff`, `FiniteFO.union_saturates`), the direct theorem in ordinary first-order relation semantics (`FiniteFO.ordinary_FO_sparse_periodicity`), and the saturation corollary (`FiniteFO.finite_family_saturation_periodicity`).

A `ConnectedGraph` is a positive finite vertex set `Fin size` with symmetric, irreflexive Boolean adjacency and an edge across every nonempty proper cut. A list of these is the disjoint union on pairs consisting of a component index and a vertex of that component. Edges are counted once per unordered pair, and summed over components; the empty list models the empty graph. For an ordinary finite simple graph, partition into path-connected components, label each component by `Fin size`, and list them in any order. The cut condition holds because any path between opposite sides of a cut crosses it, and there are no edges between components. Conversely, if vertices reachable from a given vertex did not exhaust a component, that reachable set would be a nonempty proper cut without a crossing edge. This identifies the represented graphs up to relabelling and preserves edge counts and saturation. Lean verifies the disjoint-union relation and its formula semantics; it does not include a separate conversion from Mathlib's `SimpleGraph`.

[Paper (PDF)](paper.pdf) · [LaTeX source](paper.tex)
