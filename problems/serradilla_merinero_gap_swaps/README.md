# Large-gap swap orbits and obstructions

**Source:** [Serradilla-Merinero, Question 8.2](https://arxiv.org/abs/2612.26281v1).\
**Status:** Already known for $k\ge4$, the range of the question; proved again here and checked in Lean, also for $k=3$.

## Statement and result

A static criterion is necessary and sufficient for an entire large-gap swap orbit to remain numerical and reach its canonical terminal set. Let $g$ be the genus (number of gaps) and $F_1>F_2>\cdots$ the gaps. A type-A obstruction is a numerical semigroup with $2F_k\in\{F_1,\ldots,F_{k-1}\}$; the natural domain is the condition $m\le g-k+1$ on the multiplicity $m$. For fixed $k\ge3$, the number of genus-$g$ type-A obstructions has sharp order $\Theta_k(g^{k-2})$, also on the natural domain. This answers the growth question as a polynomial order for fixed $k$; it is not an exact polynomial formula.

## Prior work

The archived paper distinguishes Question 8.2 from the previously studied stabilization of Question 8.1. [He (18 December 2026)](https://worldresearchstate.com/research/papers/WRS-P010223/v/1/), Theorems 1 and 2, answered Question 8.2 four days before this page: the same criterion for whole orbits, and a stronger count of type-A obstructions, with its leading coefficient and an eventual quasipolynomial. For $k=3$, [Serradilla-Merinero, Remark 7.3(1)](https://arxiv.org/html/2612.26281v1#S7) already gave the upper bound $O(g)$; the matching lower bound is proved here.

## Verification and files

[Archived paper](https://github.com/73is37backwards/loose-ends/blob/fe60fc6a7b565488b662e4ff084632d71a43ce5a/problems/serradilla_merinero_gap_swaps/paper.pdf) · [Lean](lean/) · [Archived technical notes and original checked sources](https://github.com/73is37backwards/loose-ends/tree/9076ae0c418c068df6aed7a87d6968b6651fdea8/problems/serradilla_merinero_gap_swaps/notes) · [Checks](scripts/)
