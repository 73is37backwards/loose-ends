# Results

[← Back to the project](README.md)

[Proofs](#proofs) · [Refutations](#refutations) · [Partial results and specific cases](#partial-results-and-specific-cases)

The index covers all problem records. Where a later result extends an earlier one, the same row links to both developments. Open a problem for its precise statement, earlier work and verification scope.

## Proofs

Statements proved here, including exact values and classifications.

| Problem | Result | Verification | Files |
| :--- | :--- | :--- | :--- |
| [Bošković–Keszegh Question 4.1](problems/boskovic_keszegh_oriented_saturation) | For every fixed oriented pattern with an arc, the deficit eventually exceeds $n\lfloor\sqrt n\rfloor$ | Lean | [Paper](problems/boskovic_keszegh_oriented_saturation/paper.pdf) · [Lean](problems/boskovic_keszegh_oriented_saturation/lean) |
| [Bošković–Keszegh: edge-ordered diamond saturation](problems/edge_ordered_diamond_d0) | All four minimum/every-insertion saturation and semisaturation functions are asymptotic to $n\log n/\log\log n$ | Lean | [Paper](problems/edge_ordered_diamond_d0/paper.pdf) · [Lean](problems/edge_ordered_diamond_d0/lean/main.lean) |
| [Bošković–Keszegh: the six central-minimum diamonds](problems/edge_ordered_diamond_family) | Complete growth classification; three exact $2n-3$ minimum-insertion counts | Lean | [Paper](problems/edge_ordered_diamond_family/paper.pdf) · [Lean](problems/edge_ordered_diamond_family/lean/main.lean) |
| [Double occurrence words of index two](problems/dow_recurrence_index) | The index-two count is $7n^3/3-6n^2-7n/3+10$; the paper also gives an index-three formula | Lean for index two; paper for index three | [Paper](problems/dow_recurrence_index/paper.pdf) · [Lean](problems/dow_recurrence_index/lean) · [Scripts](problems/dow_recurrence_index/scripts) |
| [Ivan–Jaffe: fork plus an isolated point](problems/ivan_jaffe_fork_isolate) | Exact induced saturation number $n+2$ for every $n\ge2$ | Lean | [Paper](problems/ivan_jaffe_fork_isolate/paper.pdf) · [Lean](problems/ivan_jaffe_fork_isolate/lean) |
| [Nearly-Ramsey triangles](problems/dfpp_nearly_ramsey_triangles) | Conjecture 4.1: exactly four isolated shapes and the family with a diameter | Lean | [Paper](problems/dfpp_nearly_ramsey_triangles/paper.pdf) · [Lean](problems/dfpp_nearly_ramsey_triangles/lean) · [Scripts](problems/dfpp_nearly_ramsey_triangles/scripts) |
| [O’Neill–Spiro: convex geometric matching saturation](problems/oneill_spiro_matching) | Conjecture 1: the proposed family is the unique minimum up to rotation for $r\ge3$ and $n\ge2r^5$ | Lean | [Paper](problems/oneill_spiro_matching/paper.pdf) · [Lean](problems/oneill_spiro_matching/lean/main.lean) |
| [Recursive-line Zarankiewicz number at 14 by 4](problems/zarankiewicz_rl_14x4) | Exact value 37; stabilization at 15 follows using Chen–Chen | Lean for the exact value | [Paper](problems/zarankiewicz_rl_14x4/paper.pdf) · [Lean](problems/zarankiewicz_rl_14x4/lean/main.lean) · [Scripts](problems/zarankiewicz_rl_14x4/scripts) |
| [Rivera's kth-roots conjecture](problems/rivera_kth_roots) | True for every positive $k$. Also proved independently by A. Curtis | Lean | [Paper](problems/rivera_kth_roots/paper.pdf) · [Lean](problems/rivera_kth_roots/lean) · [Scripts](problems/rivera_kth_roots/scripts) |
| [Sparse edge minima in first-order graph classes](problems/fo_sparse_graph_minima) | A finite periodic list of exact formulas below $n-B$; implies finiteness of sparse slopes for finite-family saturation | Lean | [Paper](problems/fo_sparse_graph_minima/paper.pdf) · [Lean](problems/fo_sparse_graph_minima/lean) |
| [Robust circle colourings and half-gap quadrilaterals](problems/dfpp_circular_reconfiguration) | Exact recolouring test for rational families; full classification for unordered four-gap lists with a half-circle gap | Lean | [Paper](problems/dfpp_circular_reconfiguration/paper.pdf) · [Lean](problems/dfpp_circular_reconfiguration/lean) · [Scripts](problems/dfpp_circular_reconfiguration/scripts) |
| [Li–Xu–Gerbner–Liu Conjecture 1.1](problems/li_xu_gerbner_liu_unique_diamond) | The paw and triangle-free strongly regular graphs with codegree two on nonedges are the only nontrivial uniquely diamond-saturated graphs | Lean | [Paper](problems/li_xu_gerbner_liu_unique_diamond/paper.pdf) · [Lean](problems/li_xu_gerbner_liu_unique_diamond/lean) · [Scripts](problems/li_xu_gerbner_liu_unique_diamond/scripts) |
| [Lee–Nevo triangulation extension](problems/moment_curve_triangulation_extension_4d) | Optimal $\Theta(n^2)$ time in dimensions 3 and 4 for vertices in curve order and explicit output | Paper + checks | [Combined paper](problems/moment_curve_triangulation_extension_4d/paper.pdf) · [3D development](problems/moment_curve_triangulation_extension/) · [4D Lean core](problems/moment_curve_triangulation_extension_4d/lean) · [Scripts](problems/moment_curve_triangulation_extension_4d/scripts) |
| [Oriented saturation of balanced tournament blow-ups](problems/oriented_tournament_blowup_saturation) | Exact eventual constants or two-sided linear bounds for every tournament base with a disjoint arc | Lean | [Paper](problems/oriented_tournament_blowup_saturation/paper.pdf) · [Earlier prime-base result](problems/prime_tournament_blowup_saturation/) · [Lean](problems/oriented_tournament_blowup_saturation/lean) · [Script](problems/oriented_tournament_blowup_saturation/scripts/check_all_tournament_blowup_examples.py) |
| [Oriented saturation of weighted directed triangles](problems/oriented_weighted_triangle_saturation) | Exact eventual constants in the three bounded cases, and linear bounds for every other weight triple | Lean | [Paper](problems/oriented_weighted_triangle_saturation/paper.pdf) · [Lean](problems/oriented_weighted_triangle_saturation/lean) · [Script](problems/oriented_weighted_triangle_saturation/scripts/check_weighted_triangle_witnesses.py) |
| [Oriented saturation of distinct-weight prime tournament blow-ups](problems/oriented_distinct_weight_saturation) | With pairwise distinct positive weights and a disjoint arc, saturation grows linearly for every prime base of order at least 3 | Lean for rigidity and both bounds; external substructure results | [Paper](problems/oriented_distinct_weight_saturation/all-prime-paper.pdf) · [Lean](problems/oriented_distinct_weight_saturation/lean/all_prime.lean) · [Earlier paper](problems/oriented_distinct_weight_saturation/paper.pdf) · [Earlier Lean proof](problems/oriented_distinct_weight_saturation/lean/main.lean) |
| [Oriented saturation with one doubled tournament class](problems/oriented_double_weight_saturation) | Among prime bases, only carousels give bounded saturation; exact minimum $\binom{q+2}{2}u^2$ for large hosts | Lean for the parent criterion and carousel minimum; external classification | [Paper](problems/oriented_double_weight_saturation/paper.pdf) · [Lean](problems/oriented_double_weight_saturation/lean/main.lean) · [Script](problems/oriented_double_weight_saturation/scripts/check_carousel_census.js) |
| [Oriented saturation of weighted transitive blow-ups](problems/oriented_transitive_weight_saturation/) | With arbitrary positive part sizes summing to $r$, exact minimum $E=\binom{r+1}{2}$ for $n\ge2E$ | Lean | [Paper](problems/oriented_transitive_weight_saturation/paper.pdf) · [Lean](problems/oriented_transitive_weight_saturation/lean/main.lean) · [Script](problems/oriented_transitive_weight_saturation/scripts/check_examples.js) |
| [Oriented saturation of near-uniform prime tournament blow-ups](problems/oriented_prime_near_uniform_saturation/) | With unequal weights $u<M<2u$, bounded exactly for a vertex-transitive prime base with one smallest part and all others equal; exact eventual costs | Lean | [Paper](problems/oriented_prime_near_uniform_saturation/paper.pdf) · [Lean](problems/oriented_prime_near_uniform_saturation/lean/bounded.lean) · [Script](problems/oriented_prime_near_uniform_saturation/scripts/check_examples.py) |

## Refutations

Conjectures disproved here. The verification column distinguishes Lean from written proofs with computer checks.

| Problem | Result | Verification | Files |
| :--- | :--- | :--- | :--- |
| [Damásdi–Dong–Scheucher–Zeng: transitive path saturation](problems/ddzs_transitive_saturation) | Problem 24: strict separation from the maximum avoiding order for all path orders $k,\ell\ge5$ | Lean | [Paper](problems/ddzs_transitive_saturation/paper.pdf) · [Lean](problems/ddzs_transitive_saturation/lean/main.lean) · [Scripts](problems/ddzs_transitive_saturation/scripts) |
| [O’Neill–Spiro Question 1](problems/oneill_spiro_diagonal) | Neither shared-chord pattern has saturation number asymptotic to $n^2/6$ | Lean | [Paper](problems/oneill_spiro_diagonal/paper.pdf) · [Lean](problems/oneill_spiro_diagonal/lean) |
| [O’Neill–Spiro: convex geometric $S_3$ saturation](problems/oneill_spiro_s3) | Conjecture 2 is false: the saturation number has linear order | Lean | [Paper](problems/oneill_spiro_s3/paper.pdf) · [Lean](problems/oneill_spiro_s3/lean/main.lean) · [Scripts](problems/oneill_spiro_s3/scripts/verify.py) |
| [TxGraffiti Conjecture 3](problems/txgraffiti_0003) | False in every degree divisible by 3 | Lean | [Lean](problems/txgraffiti_0003/lean) · [Scripts](problems/txgraffiti_0003/scripts) |
| [Xu–He–Lu: bipartite even-cycle saturation](problems/xu_he_lu_cycle_saturation) | Conjecture 6.2 false for all parameters; optimal linear worst-host excess and logarithmic large-host excess | Paper + checks | [Paper](problems/xu_he_lu_cycle_saturation/paper.pdf) · [Ring](problems/xu_he_lu_cycle_saturation/ring.pdf) · [Scripts](problems/xu_he_lu_cycle_saturation/scripts) |

## Partial results and specific cases

Results that settle a case or establish a bound, but do not settle the full problem. The Erdős #176 entry also records the related external resolution.

| Problem | Result | Verification | Files |
| :--- | :--- | :--- | :--- |
| [Erdős #176](problems/erdos_0176) | Proportional case resolved negatively in the [Davis collection](https://itsdavis.com/solved-conjectures/results/erdos-176-proportional/paired-scales/); our quadratic Gram bounds at smaller thresholds are separate | Paper + checks | [Paper](problems/erdos_0176/paper.pdf) · [Scripts](problems/erdos_0176/scripts) |
| [Erdős #727](problems/erdos_0727) | The cases $k=2$ and $k=3$ | Checked partial | [Paper](problems/erdos_0727/paper.pdf) · [Lean](problems/erdos_0727/lean) · [Scripts](problems/erdos_0727/scripts) |
| [Erdős #835](problems/erdos_0835) | Exponential gap for partial colorings (paper), signed gap and two-point reduction (Lean). First open case $k=16$ | Checked partial | [Papers and results](problems/erdos_0835/notes/results.md) · [Verification](problems/erdos_0835/notes/verification.md) |
| [Henning–Joos–Löwenstein–Sasse Conjecture 1](problems/haar_induced_cycles) | Half-order bound for connected cubic abelian Haar graphs and generalized dihedral cubic Cayley graphs; the general conjecture is not settled | Paper + checks | [Paper](problems/haar_induced_cycles/paper.pdf) · [Lean arithmetic](problems/haar_induced_cycles/lean) · [Script](problems/haar_induced_cycles/scripts/check_haar_quotients.py) |

**Lean** means the result was checked in Lean. **Paper + checks** means there is a written proof with computer checks, not a Lean formalization of the full result. The individual problem pages give details. Human credits and AI disclosure are in [CREDITS.md](CREDITS.md).
