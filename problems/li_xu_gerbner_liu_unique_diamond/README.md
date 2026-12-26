# Unique diamond saturation

**Source:** [Li–Xu–Gerbner–Liu, Conjecture 1.1](https://doi.org/10.1016/j.disc.2025.114874).  
**Status:** Proved; checked in Lean.

## Statement and result

On at least four vertices, a graph avoids the diamond and creates exactly one copy on inserting each missing edge if and only if it is the paw or a strongly regular graph with parameters $(n,k,0,2)$. Copies are counted by their five edges, not by their labellings.

## Prior work

Li–Xu–Gerbner–Liu classified the zero- and one-triangle cases and ruled out exactly two, three or four triangles. Their order bound excludes some larger cases as well. The argument here rules out every remaining case with at least five triangles; it does not classify strongly regular graphs.

## Verification and files

[Archived paper](https://github.com/73is37backwards/loose-ends/blob/fe60fc6a7b565488b662e4ff084632d71a43ce5a/problems/li_xu_gerbner_liu_unique_diamond/paper.pdf) · [Lean](lean/) · [Checks](scripts/)
