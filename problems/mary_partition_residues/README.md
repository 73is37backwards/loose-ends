# Residue classification of integer-base partitions

**Source:** [Żmija, 2017 preprint Problem 7.2](https://arxiv.org/abs/1710.04303v1); [Zindulka, Problem 2](https://arxiv.org/abs/2612.06707v1).\
**Status:** Proved. Complete classification for prime-supported moduli. Earlier work answered Żmija’s Problem 7.2 and refuted the first question of Zindulka’s Problem 2.

## Statement and result

Let $b_m(n)$ count partitions into powers of $m\ge2$. For a positive modulus whose prime factors divide $m$, every residue occurs infinitely often for $m\ge3$, except exactly the lifts of 7 and 11 modulo 12 when $m=6$ and 12 divides the modulus. For $m=2$, modulo $2^k$ with $k\ge3$ the recurring residues are precisely 2, 4 and 6 modulo 8; the small moduli and initial exceptions are classified in the binary paper. This gives no general classification for unsupported moduli or noninteger bases. It does not settle Zindulka’s separate question for rational bases $1<\beta\le2$ and odd moduli. The case $m=6$ also gives a negative answer to Żmija's Problem 7.2.

## Prior work

The digit formulae and congruences of Andrews–Fraenkel–Sellers and Żmija are earlier results. [Żmija](https://www.sciencedirect.com/science/article/pii/S0022314X19303555) had already proved full coverage for $3\le h\le m$. Churchhouse (1969) established the binary exclusion; the converse coverage is proved here. [He (30 November 2026)](https://worldresearchstate.com/research/papers/WRS-P000571/v/1/) answered Żmija's Problem 7.2 negatively with other recurrences, and [TrureTuring (19 December 2026)](https://github.com/the-omega-institute/trureturing/issues/45746#issuecomment-7866232092) proved the case $m=6$ modulo 12, with the missing residues 7 and 11, which refutes the first clause of Zindulka's Problem 2. The contribution here is the classification for every base $m\ge2$ and every modulus supported on its primes.

## Verification and files

Lean checks the full classification, both occurrence infinitely often and nonoccurrence, for the literal count of $m$-ary partitions. The deduction about Żmija's Problem 7.2 is only in the archived paper. The JavaScript audits are finite checks and stop with an error on any mismatch.

[Archived paper](https://github.com/73is37backwards/loose-ends/blob/fe60fc6a7b565488b662e4ff084632d71a43ce5a/problems/mary_partition_residues/paper.pdf) · [Binary paper (archived)](https://github.com/73is37backwards/loose-ends/blob/fe60fc6a7b565488b662e4ff084632d71a43ce5a/problems/mary_partition_residues/binary-paper.pdf) · [Lean](lean/) · [Archived technical notes and original checked sources](https://github.com/73is37backwards/loose-ends/tree/9076ae0c418c068df6aed7a87d6968b6651fdea8/problems/mary_partition_residues/notes) · [Checks](scripts/)
