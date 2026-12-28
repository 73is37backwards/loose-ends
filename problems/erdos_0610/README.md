# Erdős #610: clique transversals

**Source:** P. Erdős, T. Gallai and Zs. Tuza, [Covering the cliques of a graph with vertices](https://doi.org/10.1016/0012-365X(92)90681-5), Discrete Mathematics 108 (1992), 279–289, p. 280; [Erdős Problems #610](https://www.erdosproblems.com/610).\
**Status:** Partial. Stronger bound than the two earlier proofs of the first assertion of #610, by Kravatskiy and Yanitski. The stronger requested order remains unresolved by this proof.

## Statement and result

For a finite simple graph on $n$ vertices, let $\tau(G)$ be the minimum cardinality of a set intersecting each inclusion-maximal clique of size at least two. For $n\geq 2^{65536}$ we prove
$$\tau(G)\leq n-\frac1{256}\sqrt{\frac{n\log n}{\log\log n}}.$$
Consequently, uniformly in the graph, $\big(n-\tau(G)\big)/\sqrt n$ tends to infinity, as requested in the first assertion. Isolated vertices impose no condition. The stronger order $\sqrt{n\log n}$ and Erdős #151 are not settled here.

## Prior work

The first assertion was proved before this page (25 December 2026) by [Kravatskiy (22 December)](https://github.com/alexlegeartis/MathNotSlop/blob/ecfc1e3dbe1fbfba8d4982bb0f7d437713fef4a7/results/combinatorics-and-graph-theory/clique-transversal-diverging-factor/note.tex) and [Yanitski (24 December)](https://doi.org/10.5281/zenodo.25603287), both with a saving of order $\sqrt n(\log n)^{1/4}$. The saving here is larger, of order $\sqrt{n\log n/\log\log n}$; that improvement is the contribution.

Joret, Micek, Reed and Smid [state a stronger clique-colouring bound](https://arxiv.org/abs/2006.11353v2) (2021), which would imply the stronger order. A [reported objection](https://erdosproblems.ai/wiki/library/extremal_graph_theory/joret_2021_tight_bounds_clique_chromatic_number/theorem_1) to the published entropy-compression reconstruction has not been resolved in the sources examined. Our weighted local argument avoids that proof entirely. The objection is not a counterexample to the bound itself. See the [Archived priority record](https://github.com/73is37backwards/loose-ends/blob/9076ae0c418c068df6aed7a87d6968b6651fdea8/problems/erdos_0610/notes/priority.md) for precise distinctions and search limits.

## Verification and files

The complete [archived paper](https://github.com/73is37backwards/loose-ends/blob/fe60fc6a7b565488b662e4ff084632d71a43ce5a/problems/erdos_0610/paper.pdf), [Lean development](lean/main.lean), [Archived verification record](https://github.com/73is37backwards/loose-ends/blob/9076ae0c418c068df6aed7a87d6968b6651fdea8/problems/erdos_0610/notes/verification.md), and [Archived finite checks](https://github.com/73is37backwards/loose-ends/blob/9076ae0c418c068df6aed7a87d6968b6651fdea8/problems/erdos_0610/notes/finite-checks.md) include all graph hypotheses, arithmetic constants, and eventual quantifiers. Lean verifies the actual maximal-clique transversal result without unformalized mathematical premises. A separate exact [checker](scripts/verify_finite_fibers.py) exhausts labeled graphs of order at most five, testing structural identities and deliberate errors, not the asymptotic conclusion.
