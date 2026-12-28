# Double occurrence words of fixed pattern recurrence index

**Source:** [Cohen-Rider–Riehl–Wang Hu, Conjecture 6.1](https://arxiv.org/abs/2612.00880).  
**Status:** Eventual polynomiality for each fixed positive index and an explicit index-three count. The index-two cubic, checked here in Lean, was proved earlier by TrureTuring.

## Statement and result

A double occurrence word contains each symbol twice. Count words up to relabeling by how many repeat or return reductions they need to become empty. The number of words of size $n$ with index two is $7n^3/3-6n^2-7n/3+10$ for $n\ge3$. For every fixed $k\ge1$, the count has polynomial degree at most $3k-3$ for $n\ge3k-1$; the explicit index-three sextic holds for $n\ge5$. These extensions are proved in the archived paper, not in this Lean development.

## Prior work

The source reports exact agreement for $3\le n\le9$, samples larger sizes, and establishes the sufficiency of maximal reductions (Theorem 3.3). [TrureTuring #38397](https://github.com/the-omega-institute/trureturing/pull/38397) proved the index-two count using the same typed-skeleton method earlier on 2 December 2026. The proof here was obtained independently, but posted later that day. The eventual polynomiality and the index-three formula appeared in [this repository on 2 December](https://github.com/73is37backwards/loose-ends/pull/8). [Zixuan He (3 December 2026)](https://worldresearchstate.com/research/papers/WRS-P002127/v/1/) also derives the same index-three formula and proves the stronger statement that the degree is exactly $3k-3$ for every positive $k$. The latter sharpness result is not claimed here. [Earlier insertion work](https://arxiv.org/abs/1811.11739) treats when different insertions give equivalent words.

## Verification and files

[Archived paper](https://github.com/73is37backwards/loose-ends/blob/fe60fc6a7b565488b662e4ff084632d71a43ce5a/problems/dow_recurrence_index/paper.pdf) · [Lean](lean/) · [Checks](scripts/)
