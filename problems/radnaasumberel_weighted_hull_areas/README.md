# Weighted convex-hull areas and Radnaasumberel's Conjecture 1

**Source:** G. Radnaasumberel, [On some extremal problems in discrete geometry and applications of extremal graphs](https://doi.org/10.5564/jimdt.v6i1.3761), 27 December 2024, Conjecture 1, p. 15.\
**Status:** Proved. Exact weighted mixed-subset and simultaneous all-k convex-order theorem. This gives an independent public proof of Conjecture 1, whose resolution was previously announced by [Ryan O’Keeffe](https://doi.org/10.5281/zenodo.25269082) (16 December 2026; proof and Lean source not disclosed). Strict convex supremum established when the convex function is continuous at both endpoints.

## Statement and result

Let the full hull have area $V>0$, and let $A_J$ be the hull area of the labels in subset $J$. For any finite collection of subsets of arbitrary sizes with weights $w_J \ge 0$, the maximum of $\sum_J w_J A_J / V$ is the maximum total weight of subsets meeting all three colors of a three-coloring. For finite convex $\phi : [0,1] \to \mathbb{R}$ with $\phi(0) \le \phi(1)$, the exact maximum of $\sum_J w_J \phi(A_J/V)$ is $W\phi(0) + H(\phi(1)-\phi(0))$. Here $W$ is total weight and $H$ is maximum hitting weight. A triangle-cluster family attains it; strictly convex unit-area polygons approximate it when $\phi$ is continuous at both endpoints.

For all $k$-subsets with equal weights, balanced triangle multiplicities simultaneously maximize every $k$ and every such convex objective. In particular, for points $p_1,\ldots,p_n$ whose convex hull has area $V$,

$$
\sum_{i<j<\ell}\mathrm{area}(p_ip_jp_\ell)
\le V\lfloor n/3\rfloor\lfloor(n+1)/3\rfloor\lfloor(n+2)/3\rfloor.
$$

## Prior work

The unweighted triangle result is precisely [Radnaasumberel's Conjecture 1 (2024), p.15](https://doi.org/10.5564/jimdt.v6i1.3761), including its strictly convex unit-area supremum. O’Keeffe's [earlier public announcement](https://doi.org/10.5281/zenodo.25269082) (16 December 2026) claims that resolution and Lean verification, but withholds all arguments and formal source files. It does not disclose the weighted mixed-subset or simultaneous convex-order statements. Our public proof is independent. The proof uses classical constant-area shadow-system vertex slides, a discrete grouped-label support reduction, and balancing. See [paper.pdf (archived)](https://github.com/73is37backwards/loose-ends/blob/fe60fc6a7b565488b662e4ff084632d71a43ce5a/problems/radnaasumberel_weighted_hull_areas/paper.pdf), [paper.tex (archived)](https://github.com/73is37backwards/loose-ends/blob/fe60fc6a7b565488b662e4ff084632d71a43ce5a/problems/radnaasumberel_weighted_hull_areas/paper.tex), and [Archived verification.md](https://github.com/73is37backwards/loose-ends/blob/9076ae0c418c068df6aed7a87d6968b6651fdea8/problems/radnaasumberel_weighted_hull_areas/verification.md) for proof, exact scope and provisional priority assessment.

## Verification and files

Formal headline declarations in the pinned Lean development ([lean/main.lean](lean/main.lean)): `radnaasumberel_unordered`, `weightedPhi_labelled_max`, `weightedPhi_strict_lub`, `balancedTriangle_dominates`, `all_k_strict_lub`, `balanced_hit_formula`, `triangle_area_sum_bound`, and `weighted_triangle_supremum`. Actual Lebesgue area and strict-polygon approximation included. The [exact independent checker](scripts/verify_finite_labels.py) and [Archived independent audit](https://github.com/73is37backwards/loose-ends/blob/9076ae0c418c068df6aed7a87d6968b6651fdea8/problems/radnaasumberel_weighted_hull_areas/notes/independent-audit.md) document checks.
