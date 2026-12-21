# Unique diamond saturation

The diamond is a pair of triangles sharing an edge. A graph is **uniquely diamond-saturated** if it has no diamond, but adding any missing edge makes exactly one. Copies are ordinary subgraphs: two labellings of the same five edges do not count twice, and an extra edge between the tips does not disqualify a copy.

**Status: proved and checked in Lean 4.** On at least four vertices, the only such graphs are the **paw** (a triangle with one pendant edge) and strongly regular graphs with parameters $(n,k,0,2)$: every vertex has degree $k$, adjacent vertices have no common neighbor, and nonadjacent pairs have exactly two.

## Why these are the only possibilities

Give weight two to edges in triangles and weight one to other edges. Add ones on the diagonal of the adjacency matrix. In the square of this matrix, every off-diagonal entry is two except for pairs in a triangle, where it is eight. This comes directly from counting how a missing edge can complete a diamond.

The matrix commutes with its square. Reading this identity at pairs of vertices gives incompatible degree patterns whenever a graph has two or more triangles. The paw and triangle-free possibilities are then checked directly.

Li, Xu, Gerbner and Liu had already proved the triangle-free branch and the one-triangle case, and ruled out several small numbers of triangles. The new argument rules out every graph with at least two triangles, proving their Conjecture 1.1. It does not classify the strongly regular graphs with the indicated parameters. See [the published article](https://doi.org/10.1016/j.disc.2025.114874) and [the preprint](https://arxiv.org/abs/2412.17962v1).

[Paper (PDF)](paper.pdf) · [LaTeX source](paper.tex)

## Independent computational check

Run `python3 scripts/check_diamonds.py`. The script counts copies directly by five-edge sets for every labelled graph on four through seven vertices; it also checks the folded 5-cube as a $(16,5,0,2)$ example. These finite checks are not part of the proof.

## Lean

| File | Main statement |
| --- | --- |
| [`literal.lean`](lean/literal.lean) | `UniqueDiamond.actual_count_formula` counts actual five-edge subgraphs created by adding a missing edge. |
| [`classification.lean`](lean/classification.lean) | `UniqueDiamond.square_formula` and `UniqueDiamond.degree_identity` establish the matrix calculation. |
| [`main.lean`](lean/main.lean) | `UniqueDiamond.conjecture11` is the full two-way classification for `SimpleGraph` on at least four vertices. |

Run `lake build problems.li_xu_gerbner_liu_unique_diamond.lean.main` from the repository root, followed by `lake env lean .github/axioms.lean`. The top-level theorem concerns ordinary finite graphs with decidable adjacency and counts copies as subgraphs, not as embeddings. Only the standard Lean axioms are used.

## Prior and independent work

The statement and proof numbering follow Conjecture 1.1 in the linked article and preprint. The paper credits the existing local obstructions, the known triangle-free classification, and the known one-triangle case. Searches by title, DOI, arXiv identifier and the exact conjecture description across research archives and public proof repositories did not identify a prior proof ruling out every case of two or more triangles. This is not a priority guarantee.
