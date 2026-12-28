# Nathanson: higher-order r-minimal asymptotic bases

**Source:** [Nathanson, Problem 20 (2008), p. 10](https://arxiv.org/abs/0807.2073v1).  
**Status:** Proved for every integer h ≥ 3 and r ≥ 2; existence and density checked in Lean.

## Statement and result

An asymptotic basis of order h is a set A of nonnegative integers from which every sufficiently large integer is a sum of exactly h members, allowing repetitions. The basis is r-minimal if deleting any subset S preserves that property exactly when |S| < r.

We construct such a basis for every h ≥ 3 and r ≥ 2, with asymptotic density 1/h. The construction uses separated finite levels and designated sums with r disjoint representations. The density is optimal by the existing upper bound of Nathanson and Sárközy (1989).

## Prior work

Erdős and Nathanson constructed r-minimal bases of order two (1975, 1979). Their 1988 paper and [Chen–Yang (2026)](https://arxiv.org/abs/2609.08706v1) concern density constructions for ordinary minimality, not the higher-order r-minimal question. The new construction controls several prescribed representations at once.

## Verification and files

Lean checks the new existence and density construction. Optimality uses [Nathanson–Sárközy (1989), Theorem 3, p. 33](https://doi.org/10.1090/S0002-9939-1989-0973836-1) after deleting $r-1$ elements; the published upper bound is not re-proved in Lean.

[Archived paper](https://github.com/73is37backwards/loose-ends/blob/fe60fc6a7b565488b662e4ff084632d71a43ce5a/problems/nathanson_rminimal_bases/paper.pdf) · [Lean](lean/) · [Archived verification](https://github.com/73is37backwards/loose-ends/blob/9076ae0c418c068df6aed7a87d6968b6651fdea8/problems/nathanson_rminimal_bases/verification.md) · [Checks](scripts/)
