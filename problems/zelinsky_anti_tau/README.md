# Zelinsky: anti-tau numbers outnumber tau numbers

**Source:** [J. Zelinsky, Conjecture 56 (2002)](https://cs.uwaterloo.ca/journals/JIS/VOL5/Zelinsky/zelinsky9.pdf).  
**Status:** Proved; under study by the maintainer.

## Statement and result

Let the divisor function count the positive divisors of an integer. For every integer greater than 3, among the positive integers up to it, there are strictly more integers coprime to their divisor count than integers divisible by their divisor count.

## Prior work

Zelinsky proved the inequality for all sufficiently large integers (Theorem 58). This proof establishes it for every integer in the conjectured range using explicit elementary bounds and six finite interval checks. A literature screen located no earlier complete proof; priority is not guaranteed.

## Verification and files

[Archived paper](https://github.com/73is37backwards/loose-ends/blob/fe60fc6a7b565488b662e4ff084632d71a43ce5a/problems/zelinsky_anti_tau/paper.pdf) · [Lean](lean/) · [Independent finite check](scripts/check.py) · [Archived verification](https://github.com/73is37backwards/loose-ends/blob/9076ae0c418c068df6aed7a87d6968b6651fdea8/problems/zelinsky_anti_tau/verification.md)
