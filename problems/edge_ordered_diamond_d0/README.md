# Sharp first-order saturation for an edge-ordered diamond

**Status:** Proved and checked in Lean 4.

An edge-ordered graph is a finite simple graph with a strict total ordering of its edges. The diamond $D_0$ used by [Bošković and Keszegh, *Saturation of Edge-Ordered Graphs*](https://doi.org/10.37236/13742) (2026, Figure 1) has edges $ab<ac<ad<bd<bc$. A copy is not required to be induced.

For $n$-vertex hosts, consider inserting a missing edge either as the new least edge or at every possible position in the order. The host is saturated if it avoids $D_0$ and each required insertion creates a copy. Semisaturation drops the avoidance requirement, but a new copy must contain the inserted edge.

**Result.** Each of the four extremal functions is asymptotic to $n\log n/\log\log n$, with ratio tending to 1. More precisely, for integers $k\ge16$ and $(k-1)!<n\le k!$, all four values lie between $n(k-12)$ and $n(k+2)$.

## Proof sketch

1. If inserting a minimum edge $xy$ creates the diamond, two common neighbors of $x,y$ occur in opposite orders among the edges at $x$ and at $y$.
2. In a sparse host, remove a small exceptional set and randomly order the high-degree vertices. No two nonadjacent low-degree vertices without a low-degree common neighbor can both agree with this order locally. Counting local agreements forces nearly all vertices outside the high-degree set to have almost $k$ neighbors inside it.
3. For the upper bound, use $k$ hubs and give each leaf a distinct order of the hubs. Two auxiliary hubs handle insertions high in the edge order. Maximal completion on hub pairs preserves all leaf witnesses.
4. Stirling's formula yields $k\sim\log n/\log\log n$. The bounds then squeeze all four normalized functions to 1.

## Lean

The main theorem is `EdgeOrderedDiamond.ordered_diamond_asymptotic (mode) (avoid)`. It asserts `Tendsto` to 1 of the ratio of `extremalCount mode avoid n` to $n(\log n/\log\log n)$. Insertion mode selects minimum or every position; the Boolean selects whether the host must avoid $D_0$. The minimum is over hosts of exactly $n$ vertices. The `EdgeOrderedDiamond.factorial_bounds` theorem gives the finite witness and lower bound; `extremalCount_bracket` transfers them to the four minima.

| File | Contents |
|---|---|
| [lower.lean](lean/lower.lean) | Counting bound for any graph with reversed comparisons at every missing pair |
| [upper.lean](lean/upper.lean) | Construction and maximal completion for every insertion position |
| [bridge.lean](lean/bridge.lean) | Exact ordered-copy definition and finite sandwich |
| [asymptotic.lean](lean/asymptotic.lean) | Inversion of the factorial scale and squeeze argument |
| [main.lean](lean/main.lean) | The four extremal functions and their limit |

Build with `lake build problems.edge_ordered_diamond_d0.lean.main`. The two main theorems use only `propext`, `Classical.choice`, and `Quot.sound`.

## Prior and independent work

[Bošković–Keszegh, arXiv:2408.00457v2](https://arxiv.org/abs/2408.00457v2), Corollaries 19 and 53 and Theorems 23 and 54, established an $\Omega(n\sqrt{\log n})$ lower bound and an $O(n\log n/\log\log n)$ upper bound. They explicitly left the exact order for minimum insertion open after Theorem 23. Their factorial-size construction already gives the leading upper coefficient 1, and the two-hub trick is theirs. The new ingredient is the matching lower bound. The proof here uses a shorter permutation-based realization of the upper construction.

A targeted search in December 2026 by the paper's title, DOI, arXiv identifier, and the ordered-diamond terminology did not locate a previous matching lower bound in arXiv, GitHub, Palomar, Zenodo, or Preprints.org.

[Paper (PDF)](paper.pdf) · [LaTeX source](paper.tex)

