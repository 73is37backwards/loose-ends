# Chouinard's graphical t-wise balanced designs

**Source:** [Chee (1991), Conjecture 1, p. 206](https://ymchee66.github.io/home/PDF/graphical34.pdf#page=6), recording Chouinard's conjecture circulated around 1983.\
**Status:** Refuted (mixed block sizes).

## Statement and result

A graphical $t$-wise balanced design is a family of subsets (blocks) of the edges of a complete graph, invariant under relabeling its vertices, with each $t$-edge set in exactly $\lambda$ blocks. Chouinard conjectured that for fixed $\lambda$ there are only finitely many simple nontrivial designs with $t>1$.

For every $n\ge6$, put $N=\binom{n}{2}$ and $t=N-9$. Take the complements of all seven-edge graphs containing a $K_4$ and all eight-edge graphs not containing one. Every $t$-edge set belongs to exactly nine blocks. Both block sizes $t+1$ and $t+2$ occur, neither level is complete, and no block is repeated. Each four-clique in a nine-edge complement contributes three seven-edge sets and excludes three eight-edge sets; distinct four-cliques have at least nine edges in their union, so there is no double counting. Thus the fixed index $\lambda=9$ gives infinitely many designs, even with unbounded strength.

## Prior work

[Chouinard–Kramer–Kreher (1983)](https://doi.org/10.1016/0012-365X(83)90117-6) classified indices one and two. [Chee (2026), Theorem 1.1 and §6](https://arxiv.org/abs/2608.21846v1) proved finiteness for uniform block size and stated that the mixed case remained open. Our construction uses two different sizes; it does not contradict the uniform theorem. No earlier equivalent construction was found in the priority searches of 1 January 2027.

## Verification and files

[Lean](lean/main.lean) proves the complete construction, its graphical invariance, exact index, nontriviality and unbounded strength, with no external mathematical premises.
