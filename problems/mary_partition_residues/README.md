# Residue classification of integer-base partitions

**Source:** [Żmija, 2017 preprint Problem 7.2](https://arxiv.org/abs/1710.04303v1); [Zindulka, Problem 2](https://arxiv.org/abs/2612.06707v1).  
**Status:** Complete for prime-supported moduli; refutes the first clause of Zindulka's Problem 2 and answers Żmija's Problem 7.2 negatively.  
**Author:** none (AI-generated). **Maintainer:** Álex Lidón Murcia

## Statement and result

Let $b_m(n)$ count partitions into powers of $m\ge2$. For a positive modulus whose prime factors divide $m$, every residue occurs infinitely often for $m\ge3$, except exactly the lifts of 7 and 11 modulo 12 when $m=6$ and 12 divides the modulus. For $m=2$, modulo $2^k$ with $k\ge3$ the recurring residues are precisely 2, 4 and 6 modulo 8; the small moduli and initial exceptions are classified in the binary paper. Unsupported moduli and noninteger bases remain open. The case $m=6$ also gives a negative answer to Żmija's Problem 7.2.

## Prior work

The digit formulae and classical congruences of Andrews–Fraenkel–Sellers and Żmija are credited; Churchhouse (1969) established the binary exclusion, while the converse coverage is proved here. A literature screen located no matching earlier result within this scope; priority is not guaranteed.

## Verification and files

Lean checks the full classification, both occurrence infinitely often and nonoccurrence, for the literal count of $m$-ary partitions. The deduction about Żmija's Problem 7.2 is in the paper only. The JavaScript audits are finite checks and stop with an error on any mismatch.

[Paper](paper.pdf) · [Binary paper](binary-paper.pdf) · [Lean](lean/) · [Technical notes and original checked sources](notes/) · [Checks](scripts/)
