# Positive link Turán density of binary basis hypergraphs

**Source:** [Calbet, BCC30 Problem 30.5 (2024), pp. 4–5](https://arxiv.org/abs/2409.07216); [Behague–Calbet, Question 4.2, v2, p. 9](https://arxiv.org/abs/2612.21140).\
**Status:** Partial; a uniform positive lower bound for all binary basis hypergraphs of rank at least three.

## Statement and result

For an $s$-uniform hypergraph $H$, let $H^{(r)}$ add the same $r-s$ new vertices to each edge. Which $H$ have $\lim_{r\to\infty}\pi(H^{(r)})=0$?

Let $B_s$ have the nonzero vectors of $\mathbb F_2^s$ as vertices and all bases as edges. For every $n\ge r\ge s\ge3$, the maximum density of an $n$-vertex $r$-graph avoiding $B_s^{(r)}$ is at least $5/18$. Hence the limiting link Turán density is positive. Accepting increasing maximal minors with one fixed nonzero determinant in $\mathbb F_3$ excludes the augmented Fano complement by the three-term Plücker relation. The rank-three obstruction extends to all higher ranks. The general classification remains open.

## Prior work

[Carptopus, 2 September 2026](https://doi.org/10.5281/zenodo.22253788), gives an obstruction using homomorphisms to finite-field basis hypergraphs. The binary rank-three basis hypergraph maps to the ordinary basis hypergraph over every finite field (the zero-one integer matrix of every basis triple has determinant $\pm1$), so that criterion does not detect it. [Feng](https://arxiv.org/abs/2611.38695) studies sign-symmetric determinant filters; the singleton filter here uses order. [Pikhurko, Yang and Zhu](https://arxiv.org/abs/2610.11757), Theorem 1.6, bound $\pi(H^{(r)})$ below by $1/(r(\log r)^{1+o(1)})$ when the incidence matrix of $H$ has full column rank; that bound tends to zero. No earlier proof of a positive limit for these hypergraphs was found.

## Verification and files

[Lean](lean/main.lean) proves the finite bound and its limit consequence for every rank, including the determinant identity, Fano obstruction, rank count and averaging. The limit statements explicitly assume convergence of the defining Turán sequences, known by the usual averaging argument; convergence itself and the prior-work comparison are not formalized.
