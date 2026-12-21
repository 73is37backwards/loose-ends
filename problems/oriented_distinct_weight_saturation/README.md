# Linear oriented saturation from two prime deletion cards

[Paper](paper.pdf) · [TeX source](paper.tex) · [Lean proof](lean/main.lean) · [All results](../../RESULTS.md)

Replace each vertex of a prime tournament by an independent set, with a different positive size for each set. Add a disjoint directed edge to the pattern. If deleting either of two distinct vertices of the base leaves a prime tournament, the oriented saturation number grows linearly. Here “prime” means that no proper set of at least two vertices looks the same to every vertex outside it.

More precisely, let $r$ be the sum of the weights. Every saturated $n$-vertex host with $m$ arcs satisfies $n\le 2m+1$. For $n\ge r$ there is a saturated host with at most $rn$ arcs. The lower bound comes from comparing copies that avoid specified vertices: different sizes align their parts, and the two deletion cards would force opposite directions on one pair if the host had two isolated vertices.

The criterion in particular applies to all even-order prime tournaments, by results of Schmerl–Trotter and Belkhechine–Boudabbous–Dammak. The paper gives a six-vertex example with exactly two prime deletion cards. This is a sufficient condition for the linear branch of [Bošković–Keszegh Question 4.4](https://arxiv.org/abs/2610.18600v1), not a classification of all weighted patterns.

## Verification

Lean 4.36 and Mathlib 4.36 verify the criterion for literal oriented saturation, including both quantitative bounds, and a six-vertex example with two prime cards and at least one nonprime card. The even-order corollary uses the external tournament results cited in the paper. Primality of the example's other deletion cards is excluded in the paper by naming a module in each.

From the repository root:

```sh
lake build problems.oriented_distinct_weight_saturation.lean.main
```

Compile the TeX source twice with a standard LaTeX installation to reproduce the paper.
