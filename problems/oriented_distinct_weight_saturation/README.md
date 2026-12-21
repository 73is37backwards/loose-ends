# Linear oriented saturation for distinct weights on prime tournaments

[Paper](all-prime-paper.pdf) · [TeX source](all-prime-paper.tex) · [Lean proof](lean/all_prime.lean) · [Earlier two-card paper](paper.pdf) · [All results](../../RESULTS.md)

Replace every vertex of a prime tournament of order at least three by an independent set, with positive pairwise distinct sizes, and include a disjoint directed edge in the pattern. Then oriented saturation always grows linearly, even when none of the tournament's single-vertex deletions is prime.

More precisely, if $r$ is the sum of the sizes, every saturated host with $n$ vertices and $m$ arcs satisfies $n\le 2m+1$. For every $n\ge r$ there is a saturated host with at most $rn$ arcs.

A deletion card is what remains after removing a base vertex. When a card is not prime but comes from adding one vertex to a prime subtournament, the extra vertex either lies entirely before or after it, or forms a twin pair with one of its vertices. Comparing directed cuts of the same size recovers the labels in either case. Two such rigid cards are enough for the lower bound.

## Verification

Lean 4.36 and Mathlib 4.36 check the cut and card rigidity, the whole order-three case, and the two literal saturation bounds from a structural certificate. Two classical prime-subtournament results, cited in the paper, give that certificate for all larger prime bases. This is not a classification for repeated sizes or nonprime bases.

```sh
lake build problems.oriented_distinct_weight_saturation.lean.all_prime
```

The [earlier paper](paper.pdf) and [Lean module](lean/main.lean) keep the two-prime-card criterion and its six-vertex example. The new paper removes the two-prime-card assumption. The TeX source takes two standard LaTeX runs to reproduce the PDF.
