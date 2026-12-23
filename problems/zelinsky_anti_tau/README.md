# Zelinsky: anti-tau numbers outnumber tau numbers

**Source:** [J. Zelinsky, Conjecture 56 (2002)](https://cs.uwaterloo.ca/journals/JIS/VOL5/Zelinsky/zelinsky9.pdf).  
**Status:** Proved.  
**Author:** none (AI-generated). **Maintainer:** Álex Lidón Murcia

## Statement and result

Let the divisor function count the positive divisors of an integer. For every integer greater than 3, among the positive integers up to it, there are strictly more integers coprime to their divisor count than integers divisible by their divisor count.

## Prior work

Zelinsky proved the inequality for all sufficiently large integers (Theorem 58). This proof establishes it for every integer in the conjectured range using explicit elementary bounds and six finite interval checks. A literature screen located no earlier complete proof; priority is not guaranteed.

## Verification and files

[Paper](paper.pdf) · [Lean](lean/) · [Independent finite check](scripts/check.py) · [Verification](verification.md)
