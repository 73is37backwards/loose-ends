# Erdős #835: Partial results and limitations

[Problem overview](../README.md) · [Notes index](README.md)

## Exponential gap, 12 December 2026

[An exponential gap for partial colorings of Johnson graphs (archived)](https://github.com/73is37backwards/loose-ends/blob/fe60fc6a7b565488b662e4ff084632d71a43ce5a/problems/erdos_0835/stability.pdf) · [Checks and limitations](../PROBLEM.md#repair-and-distance)

Written proof, under study. For $k\ge65536$ any proper partial $(k+1)$-coloring with $m\le 2^{k/1024}$ blanks can be completed after changing at most $m/2000$ assigned colors. Exactly one full coloring lies within this cost bound. In particular, if a full coloring is impossible then every assignment of the colors to all vertices has more than $2^{k/1024}$ monochromatic edges. For prime $k+1$ the maximum packing size $A(2k,4,k)$ either attains $N=\binom{2k}{k}/(k+1)$ or falls short by more than $2^{k/1024}$. No symmetry is assumed. The threshold is exponentially small relative to the graph.

Checked in Lean. For $k\ge32$, assign integer weights to the vertices with sum one through each $(k-1)$-set. If any weight lies outside $`\{0,1\}`$, at least $2^{\lfloor k/32\rfloor}$ do. In a signed coloring each vertex has $k+1$ integer coordinates summing to one, and each coordinate satisfies the same face equations. Fewer than $2^{\lfloor k/32\rfloor}$ vertices with any negative coordinate force the original property. Signed colorings exist for every prime $k+1$ by integral design theory. We have no construction with that few negative vertices.

1. For a packing, prescribe the low-order moments of an integer correction using its uncovered faces. Reconstruct the higher moments one at a time by subtracting a median after a parity change of sign. The cube edge inequality bounds the growth of the total absolute weight. Small support then forces the right layer and all face equations.
2. In an integer solution project exceptional blocks outside one of them. A quadratic identity for the up and down maps forces a new exceptional projection one or two levels higher. Following the projections with a fixed test set gives the exponential count. This is the part formalized in Lean.
3. The correction is too small to leave any exceptional entries. Count the edges of the symmetric difference to bound the number of changes. The minimum support of a nonzero balanced function forces the separately repaired classes to partition the vertices.

## Finite repair, shortening and distance, 12 December 2026

[Repairing partial colorings of Johnson graphs and measuring the distance between Steiner systems](../repair.pdf) · [Source](../repair.tex)

1. A nonempty divisible leave without a full boundary has at least $k(k-1)$ faces. The written proof classifies equality for $k\ge5$. For $k\ge9$ and fewer than $2k$ blanks a proper partial coloring has a unique repair at cost at most two. The worst-case costs, whenever a full coloring exists, are zero below $k$ blanks, one from $k$ to $2k-3$ and two thereafter in this range. For even admissible $k\ge16$ the first four deficiencies of maximal packings are $0,k-1,2k-4,2k-3$ if a full system exists.
2. For even $k\ge2$ an arbitrary proper $(k+1)$-coloring of $J(2k-2,k-1)$ extends uniquely to the full graph by two missing-color steps and complementation. Existence in both directions is checked in Lean. At $k=16$ the smaller problem has 155,117,520 vertices instead of 601,080,390. It is still unsolved.
3. A Steiner trade of small volume must contain many transversals of one matching. Counting induced edges in its intersection classes gives a lower bound $\Omega(2^k k^{\log_2(4/3)/4})$ on the symmetric difference of two full systems, and on every two-color component. This improves the $2^k$ bound in the research notes. At $k=16$ the matching argument gives 66,368 blocks per side, raised to 69,632 by the published trade spectrum. At $k=18$ it gives 360,504. All statements about distances between full systems require two distinct systems.

## Symmetry bound, 12 December 2026

[How much symmetry can a first solution to Erdős problem 835 have? (archived)](https://github.com/73is37backwards/loose-ends/blob/fe60fc6a7b565488b662e4ff084632d71a43ce5a/problems/erdos_0835/symmetries.pdf) · [Verification record](../PROBLEM.md)

Written proof, under study. If k is the least solution above 2, the group of point permutations preserving the color partition has order at most k². The permutations may relabel the colors. For k = 16 the only group orders left by the argument are 1, 3, 5, 7, 15, 17 and 21. These are necessary conditions. No solution is known, and an asymmetric one would satisfy the bound.

1. Complete the matching of an involution by pairing its two fixed points. A transversal meets its image once, impossible for two blocks. Every union of pairs must be a block. The matching identity forbids these counts in a single S(k−1,k,2k) for even k ≥ 4.
2. In a coloring, every involution acts freely on points and fixes all colors, as in [Yu’s 30 November result](prior_work.md#prior-and-independent-work). When 4 divides k the group has odd order. This excludes dihedral symmetry for every candidate, independently of the D₁₇ computation.
3. At a least solution an element of prime order p fixes at most p points. The proof of the group bound uses this on normal prime-power subgroups and their point stabilizers. The nonsolvable case uses Feit–Thompson and Gorenstein–Walter.
4. Separately, at k = 18 a symmetry with twelve triples and seven fixed colors forces P(6). The exclusion uses [Kramer and Mesner (1974)](https://doi.org/10.1016/0097-3165(74)90054-5).

The independently developed cyclic rigidity branch already obtains the same group-order list at k = 16 and the reduction to P(6) at k = 18. It also excludes involutions at k = 18. Its coloring-level involution results are now part of the shared Lean library. See [the comparison of the two cases](symmetry/symmetries_k16_k18.md) and [PR #19](https://github.com/73is37backwards/loose-ends/pull/19).

The single-system obstruction, the coloring results for even k ≥ 6, the fixed-point bound for a least solution in that range and the reduction to P(6) are checked in Lean. The group-order arguments are written proofs, pending independent review.

## The cases k = 10 and 12

Two k-sets that share k−1 points lie in one (k+1)-set, so they get different colors. Now fix a (k−1)-set U. The k+1 sets U ∪ {y} pairwise share U, so they take all k+1 colors, each exactly once. Every color class is therefore a Steiner system S(k−1, k, 2k). Taking derived designs k−5 times leaves an S(4, 5, k+5). No S(4, 5, 15) exists (Mendelsohn and Hung, 1972), and no S(4, 5, 17) either (Östergård and Pottonen, 2008). That rules out k = 10 and k = 12. [paper.tex](../paper.tex) has the details.

This particular method stops there: nonexistence of S(4,5,21) would exclude k = 16, and nonexistence of S(6,7,25) would exclude k = 18. The first is still open in [Kiermaier–Krčadinac–Wassermann (2026), §4](https://link.springer.com/article/10.1007/s10623-026-01888-w); the [S(6,7,25) research dossier](https://research.houseofvibe.ai/problem/steiner-extension-6-7-25/) records restricted obstructions, not an unrestricted solution. These are sufficient obstructions, not the only possible routes. For any k ≥ 7 the same chain would also give an S(6, 7, k+7), and no nontrivial Steiner system with t ≥ 6 has ever been constructed explicitly.

Both exclusions were already established in Jørgensen's [Example 4.6 (2025)](https://arxiv.org/abs/2502.15019) via constant-weight bounds; the derived-design proof was posted in the [forum](https://www.erdosproblems.com/forum/thread/835) on 21 May 2026 and in [formal-conjectures pull request #8338](https://github.com/google-deepmind/formal-conjectures/pull/8338) (26 November 2026). See [prior work](prior_work.md).
