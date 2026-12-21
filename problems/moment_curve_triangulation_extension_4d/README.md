# Optimal triangulation extension in dimensions three and four

**Source:** Seunghun Lee and Eran Nevo, [arXiv:2511.14176v2](https://arxiv.org/abs/2511.14176v2) (2025), Problem 5.1; Problem 4.1 in the [FPSAC 2026 version](https://www.mat.univie.ac.at/~slc/wpapers/FPSAC2026/11.html).

**Status:** The running-time problem is settled in both requested dimensions for ranked input and explicit output. This folder contains the dimension-four construction and the combined paper. The [dimension-three development](../moment_curve_triangulation_extension) is separate.

Given a complex on $n$ ordered moment-curve points in dimension 3 or 4, compute a triangulation of their convex hull that contains the complex, without adding points. The worst-case running time is $\Theta(n^2)$ in the word-RAM model, with $O(n^2)$ auxiliary words, for a list of simplices with no repetitions and an explicit list of output top simplices. Sorting unordered coordinates adds $O(n\log n)$ parameter comparisons. The earlier existence theorem is due to Lee and Nevo.

## How dimension four works

1. **Keep the prescribed triangles.** An alternating sequence of six distinct ranks is the only conflict between two triangles. Within one row (triples sharing their first vertex), there are no conflicts. Prescribed triangles in later rows give a table that can be precomputed.
2. **Generate only admissible triples.** Earlier rows impose an upper cutoff for the last vertex of a candidate triple. An integer calendar updates these cutoffs, and a range-minimum structure reports the candidates that also pass the prescribed-face test. The resulting maximal compatible triangle family is the complete triangle skeleton of an extension.
3. **Recover the 4-simplices.** Contract the second surviving vertex onto the first, recovering just the link at each step from sparse lists. Reverse the contractions using additions and deletions of root cells.
4. **Match the lower bound.** Every four-dimensional triangulation on the same vertices has $\binom{n-3}{2}$ top simplices, so an explicit output is already quadratic.

[Combined paper](paper.pdf) · [TeX source](paper.tex) · [Dimension-three proof and files](../moment_curve_triangulation_extension).

## Lean

| Declaration | What it checks |
| :--- | :--- |
| `MomentCurve4.threshold_test` | Exact equivalence between the two threshold inequalities and compatibility with earlier triangles and all prescribed triangles. |
| `MomentCurve4.actual_calendar_test` | The same test with calendar outputs satisfying the stated minimum invariant. |
| `MomentCurve4.greedy_maximal` | The greedy completion keeps every required triangle, is compatible, and has a witness against every omitted candidate. |
| `MomentCurveCalendar.deepest_cache_gives_global_min` | Reading the deepest nonempty future cache gives the global future minimum when the leaf is empty and the cache invariants hold. |

The formal files check the order-only tests, maximality, and the calendar's order and minimum invariants. They do not model mutable arrays, running time, the geometric implications, or the sparse reconstruction. Those are proved in the paper.

```sh
lake build problems.moment_curve_triangulation_extension_4d.lean.main
```

## Script

[check_quadratic_extension_d4.py](scripts/check_quadratic_extension_d4.py) implements the algorithms and runs exact checks. It reconstructs all 5,231 cyclic triangulations in the independent flip census for $n=5,\ldots,10$, checks 532 partial inputs and six larger inputs, and rejects three deliberately wrong variants. The Python program is a reference implementation, not a proof of the word-RAM cost.

```sh
python3 scripts/check_quadratic_extension_d4.py
```

## Prior and independent work

Lee and Nevo proved existence, gave the earlier $O(n^5)$ algorithm and noted the quadratic lower bound for explicit output. [Rambau and Santos](https://doi.org/10.1006/eujc.1999.0321) proved the adjacent contraction; [Oppermann and Thomas](https://doi.org/10.4171/JEMS/345) use contraction and vertex figures and give the exact number of top cells. [Froese and Renken](https://doi.org/10.1007/s00493-020-4369-5) supply the reconstruction formula in each three-dimensional link. The contribution here is a quadratic construction for dimension four and the resulting optimal bound, not these geometric or structural facts. Searches in December 2026 by problem number, source title, prescribed cyclic triangulation and noninterleaving formulations did not find an earlier quadratic construction for the same problem.
