# Counterexample to the palindromic polynomial-pair conjecture

**Source:** [Ezerman–Meyer–Solé, Conjecture 4](https://arxiv.org/abs/1210.7593).  
**Status:** Already known; refuted earlier by Ayre. Another infinite family of counterexamples, checked in Lean.

## Statement and result

The pair $78,87542917$ reverses multiplicatively but its rational digit-polynomial products are different (a carry occurs). Separated decimal blocks yield infinitely many counterexamples. No minimality or result on Conjecture 11 is claimed.

## Prior work

The conjecture is from the 2012 preprint and 2015 journal article. The exact polynomial statement is formalized. [Luke Michael Ayre (LuminaBench)](https://github.com/LuminaBench/solved-conjectures/blob/51754c6af44ad956614d406ef3183cb160dbccaf/solves/decimal-reversal-carries/paper.tex) published an infinite family on 3 December 2026, before our independent publication on 22 December. Both proofs use separated decimal blocks; ours uses a different seed, not a new refutation.

## Verification and files

[Archived paper](https://github.com/73is37backwards/loose-ends/blob/fe60fc6a7b565488b662e4ff084632d71a43ce5a/problems/palindromic_polynomial_pairs/paper.pdf) · [Lean](lean/) · [Archived technical notes and original checked sources](https://github.com/73is37backwards/loose-ends/tree/9076ae0c418c068df6aed7a87d6968b6651fdea8/problems/palindromic_polynomial_pairs/notes)
