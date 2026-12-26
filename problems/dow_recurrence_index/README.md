# Double occurrence words of pattern recurrence index two

**Source:** [Cohen-Rider–Riehl–Wang Hu, Conjecture 6.1](https://arxiv.org/abs/2612.00880).  
**Status:** Proved; index two checked in Lean. TrureTuring had proved index two some hours earlier.

## Statement and result

A double occurrence word contains each symbol twice. Count words up to relabeling by how many repeat or return reductions they need to become empty. The number of words of size $n$ with index two is $7n^3/3-6n^2-7n/3+10$ for $n\ge3$. The archived paper also treats index three and eventual polynomiality; those parts are not formalized.

## Prior work

The source checked $3\le n\le20$ and established optimal maximal reductions (Theorem 3.3). [TrureTuring #38397](https://github.com/the-omega-institute/trureturing/pull/38397) proved the index-two count using the same typed-skeleton method earlier on 2 December 2026. The proof here was obtained independently, but posted later that day. The eventual polynomiality and index-three formula are separate contributions. [Earlier insertion work](https://arxiv.org/abs/1811.11739) treats when different insertions give equivalent words.

## Verification and files

[Archived paper](https://github.com/73is37backwards/loose-ends/blob/fe60fc6a7b565488b662e4ff084632d71a43ce5a/problems/dow_recurrence_index/paper.pdf) · [Lean](lean/) · [Checks](scripts/)
