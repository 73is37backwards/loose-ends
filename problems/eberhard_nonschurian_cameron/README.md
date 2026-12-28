# Primitive Cameron sandwiches in all higher Johnson ranks

**Source:** Sean Eberhard, [*Hamming sandwiches*](https://doi.org/10.1007/s00493-023-00004-z), §4 (2022 preprint; 2023 journal article).\
**Status:** Proved. All-parameter construction; sharp transfer threshold. Not the Sandwich Conjecture.

## Statement and result

A pair of tuples of $k$-sets has a coordinate-by-coordinate list of distances. A Cameron sandwich colors such pairs using at least as much information as the histogram of that list but no more than the list itself. For every $k\ge 2$ and $m\ge 2k+1$, we construct one on $4(k+1)$ coordinates whose colors cannot be the pair-orbits of any permutation group. No nontrivial partition of the vertices can be described as a union of colors (scheme primitivity), yet the full color-preserving group preserves one.

For fixed $k$ and dimension, checking coherence at any one admissible $m\ge 2k$ suffices for all admissible $m$.

## Prior work

Eberhard's Theorem 1.6 gave a binary example ($k=1$); his §4 reported that no nonschurian examples were known for $k>1$. We lift his order-16 group from §3.1.3 using four permutation signs. [Eberhard–Muzychuk](https://doi.org/10.5802/alco.271) classify possible primitive fusions for large ground sets; they do not supply this higher-rank construction.

## Verification and files

[Archived paper](https://github.com/73is37backwards/loose-ends/blob/fe60fc6a7b565488b662e4ff084632d71a43ce5a/problems/eberhard_nonschurian_cameron/paper.pdf) · [Lean](lean/main.lean) · [Independent finite check](scripts/check_smallest.js) · [Archived review and reproducibility](https://github.com/73is37backwards/loose-ends/blob/9076ae0c418c068df6aed7a87d6968b6651fdea8/problems/eberhard_nonschurian_cameron/verification.md). Lean checks the two theorems using actual tuples of $k$-sets and actual intermediate-vertex counts; the finite test is supplementary.
