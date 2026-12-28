# Erdős #727

**Source:** [Erdős Problems #727](https://www.erdosproblems.com/727); [Erdős–Graham–Ruzsa–Straus (1975), p. 90](https://fanchung.ucsd.edu/ron/papers/75_03_prime_factors.pdf#page=8).\
**Status:** Already known; partial formalization of earlier candidate proofs: the cases $k=2,3$ and their quantitative family bounds are checked in Lean. A later solution for all $k$ has been announced.

## Statement and result

Are there infinitely many $n$ such that $((n+k)!)^2$ divides $(2n)!$ for fixed $k\ge2$? Yes for $k=2$ and $k=3$. The $k\ge4$ cases are not formalized here.

## Prior work

Both proofs formalize the September 2026 candidate arguments by Rexyysilent ([k=2](https://github.com/Rexyysilent/erdos-727-k2-candidate), [k=3](https://github.com/Rexyysilent/erdos-727-k2-candidate/blob/607906b41066d534b9a9c3b2b7c4cfc68eb1a982/papers/k3-extension-2026-09-17.pdf)), including the same explicit families and constants. [Tianyue Dai (16 December 2026)](https://github.com/Timony2008/erdos-727/releases/tag/v1.0.0) subsequently announced a solution for all $k$ with a reported Lean verification using Elias’s work on Problem 396. We checked the elementary transfer but have not independently replayed that external proof.

## Verification and files

[Archived paper](https://github.com/73is37backwards/loose-ends/blob/fe60fc6a7b565488b662e4ff084632d71a43ce5a/problems/erdos_0727/paper.pdf) · [Lean](lean/) · [Checks](scripts/) · [Archived technical notes and computed counts](https://github.com/73is37backwards/loose-ends/blob/9076ae0c418c068df6aed7a87d6968b6651fdea8/problems/erdos_0727/NOTES.md)
