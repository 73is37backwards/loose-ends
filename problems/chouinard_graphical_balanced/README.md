# Chouinard's graphical t-wise balanced designs

**Source:** [Chee (1991), Conjecture 1, p. 206](https://ymchee66.github.io/home/PDF/graphical34.pdf#page=6), recording Chouinard's conjecture circulated around 1983; precise form in [Chee (2026), §1](https://arxiv.org/abs/2608.21846v1).\
**Status:** Refuted; the counterexample was already known (Ziegler, 31 December 2026), the sharp minimum index is new.

## Statement and result

A graphical $t$-wise balanced design is a family of subsets (blocks) of the edges of a complete graph, invariant under vertex relabeling, with each $t$-edge set in exactly $\lambda$ blocks. Chouinard conjectured that, for each fixed $\lambda$, only finitely many are simple and nontrivial. Here nontrivial means that $t\ge2$, every block has more than $t$ edges but not all $N=\binom{n}{2}$ of them, and no block size contains every edge set of that size.

The least positive index allowing infinitely many such designs is exactly $9$. For every $n\ge6$, put $t=N-9$. Take the complements of seven-edge graphs containing a $K_4$ and eight-edge graphs not containing one. Each $t$-edge set lies in nine blocks; both sizes occur, neither level is complete, and no block is repeated.

Conversely, designs on sufficiently many vertices have $q=N-t\le\lambda$. For $\lambda<9$, matching and weighted incidence equations reduce the remaining cases to graph classes with at most six edges, checked against rows with at most seven edges. The certificate excludes every such case, giving an explicit vertex cutoff for each smaller index.

## Prior work

[Chouinard–Kramer–Kreher (1983)](https://doi.org/10.1016/0012-365X(83)90117-6) classified indices one and two. [Chouinard (1996)](https://doi.org/10.1016/0012-365X(95)00117-F) bounded the vertex count for fixed strength and index. [Chee (2026), Theorem 1.1 and §6](https://arxiv.org/abs/2608.21846v1) proved finiteness for uniform block size and left mixed sizes open. [Ziegler (31 December 2026)](https://doi.org/10.5281/zenodo.25827989) first published the counterexample above, the same family with index nine, also checked in Lean. We use the full-star descent from 1983 and Chee's three-size test graph, and reconstruct a vertex bound. No earlier proof that every smaller index fails was found in the searches of 1 January 2027.

## Verification and files

[Lean](lean/main.lean) proves the counterexamples, explicit vertex cutoff and sharp minimum index, including the graph representative coverage and all finite arithmetic certificates, with no external mathematical premises.
