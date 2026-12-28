# Augmented generalized happy functions

**Source:** [Baker Swart et al., Conjecture 3.3 (2017; preprint C2.3 in 2014)](https://arxiv.org/abs/1410.0297v2).  
**Status:** Proved; checked in Lean.

## Statement and result

For every odd base $b\ge3$ and positive odd constant $c$, the function $S(n)=c+\sum d_i^2$ has arbitrarily long runs of consecutive positive integers attracted to any prescribed periodic cycle. More generally, any finite set has a translate entering a prescribed cycle after a common number of steps.

## Prior work

[Baker Swart et al.](https://arxiv.org/pdf/1410.0297v2) obtained runs with step two for all odd bases (Theorem 3.2) and consecutive runs for odd $3\le b\le9$ and odd $1\le c\le9$ (Theorem 4.1). The argument here extends their backward-transfer and merging techniques to every odd $b\ge3$ and positive odd $c$. A literature screen located no matching earlier result within this scope; priority is not guaranteed.

## Verification and files

Lean checks both statements from the `Nat.digits` definition: `Happy.swart_beck_conjecture` for consecutive runs and `Happy.finite_cycle_good` for finite sets, using only `propext`, `Classical.choice` and `Quot.sound`. The scripts are finite checks only.

[Archived paper](https://github.com/73is37backwards/loose-ends/blob/fe60fc6a7b565488b662e4ff084632d71a43ce5a/problems/augmented_happy_functions/paper.pdf) · [Lean](lean/) · [Archived technical notes and original checked sources](https://github.com/73is37backwards/loose-ends/tree/9076ae0c418c068df6aed7a87d6968b6651fdea8/problems/augmented_happy_functions/notes) · [Checks](scripts/)
