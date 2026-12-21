# Optimal triangulation extension on the three-dimensional moment curve

**Source:** Seunghun Lee and Eran Nevo, [arXiv:2511.14176v2](https://arxiv.org/abs/2511.14176v2) (2025), Problem 5.1; Problem 4.1 in the [FPSAC 2026 version](https://www.mat.univie.ac.at/~slc/wpapers/FPSAC2026/11.html).

**Status:** The worst-case running time is settled in dimension 3 for ranked input and explicit output. For dimension 4 and the combined statement, see the [companion result](../moment_curve_triangulation_extension_4d).

The input is a geometric simplicial complex on $n$ points of the moment curve $t\mapsto(t,t^2,t^3)$. Extend it to a triangulation of their convex hull, without adding points. Given the vertex ranks and a list of the input's maximal simplices or distinct faces, the algorithm runs in deterministic $O(n^2)$ time and uses $O(n^2)$ auxiliary words. For an explicit list of tetrahedra, some inputs require $\Omega(n^2)$ output. Sorting unranked vertices adds $O(n\log n)$ coordinate comparisons; arbitrary-precision coordinate costs are not included.

The algorithm returns the extension with the greatest edge set: it contains every edge that occurs in any extension. This does not mean that it contains the other extensions' tetrahedra.

## Proof in four steps

1. A fixed triangle $a<b<c$ excludes exactly the edges $uv$ with $a<u<b<v<c$. The resulting rectangles in the edge matrix can all be marked with four updates each and a two-dimensional prefix sum. An extension must contain the prescribed edges and avoid the excluded edges. The alternating intersection criterion proves that these two conditions also suffice to preserve each prescribed triangle and tetrahedron.
2. On the interior vertices, triangulations correspond to persistent graphs: graphs containing consecutive pairs and satisfying the X and Bar properties. The allowed graph satisfies X. Keeping exactly the edges with a shorter Bar split produces its greatest persistent subgraph. The key lemma proves that these deletions preserve X.
3. For each pair $i<j$, the sweep tests only the largest previously retained neighbor of $i$ below $j$. Consecutive neighbors in a persistent graph are adjacent, so this one split suffices. Decreasing row order makes the lookup available when needed.
4. Froese and Renken's reconstruction assigns one tetrahedron to each interior edge. Two scans compute the relevant nearest neighbors. Prescribing all edges is a legal input and forces $\binom{n-2}{2}$ tetrahedra.

The [paper](paper.pdf) provides the full proof, a worked example, and the precise cost model. [TeX source](paper.tex).

## Lean

| Declaration | What it checks |
| :--- | :--- |
| `MomentCurve3.greatest_persistent_subgraph` | If an allowed graph satisfies X and contains consecutive pairs, its support graph is persistent, lies in the allowed graph, and contains every persistent subgraph. |
| `MomentCurve3.persistent_completion_iff` | Prescribed forward edges admit a persistent completion in the rectangle-defined allowed graph exactly when the support graph contains them. |
| `MomentCurve3.scanRow_correct` | Under correct lookups in later rows and the stated initial neighbor invariant, the row sweep agrees with the support recurrence. |
| `MomentCurve3.twice_denseCells` | The exact number of nonconsecutive cells visited on `n+2` interior vertices is `n*(n+1)/2`. |

[Formal proof](lean/main.lean). The file verifies the order-only core and the row invariant. It does not formalize the geometric correspondence, the whole machine-level implementation or its time and space bounds.

```sh
lake build problems.moment_curve_triangulation_extension.lean.main
```

## Scripts

| Script | What it checks | Result |
| :--- | :--- | :--- |
| [check_quadratic_extension.py](scripts/check_quadratic_extension.py) | All extensions for 360 prescribed-face inputs on 4–9 vertices, geometric and face checks, larger instances and a mutation that removes the forbidden rectangles. | All ordinary checks pass. The mutation loses the prescribed triangle $(0,2,4)$ and is rejected. |

```sh
python3 scripts/check_quadratic_extension.py
```

## Prior and independent work

- Lee and Nevo proved that an extension exists in dimensions 3 and 4 (Theorem 1.2(i)), gave an $O(n^5)$ computation (Proposition 5.2) and noted the worst-case lower bound from explicit output. Their Proposition 2.2 supplies the alternating intersection criterion.
- [Froese and Renken](https://doi.org/10.1007/s00493-020-4369-5) proved the correspondence with persistent graphs and its inverse. The existence of a greatest edge set also follows from their order comparison and the lattice description used by Lee and Nevo. It is not claimed as a new existence theorem.
- The contribution is the quadratic construction for a prescribed complex, via the greatest persistent subgraph within an allowed graph. Searches in December 2026 by source identifier, problem title, and related terminology for prescribed cyclic triangulation and persistent or terrain-like graphs did not find an earlier quadratic algorithm for this problem.
