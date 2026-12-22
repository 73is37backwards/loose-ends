# Zelinsky: tau numbers between consecutive squares

**Source:** [J. Zelinsky, Conjecture 30 (2002), p. 8](https://cs.uwaterloo.ca/journals/JIS/VOL5/Zelinsky/zelinsky9.pdf).  
**Status:** Proved.  
**Author:** [Álex Lidón Murcia](../../CREDITS.md#human-credits) (draft under author review).

## Statement and result

A tau number is a positive integer divisible by its number of positive divisors. For every sufficiently large integer $n$, there is a tau number strictly between $n^2$ and $(n+1)^2$. The proof gives an explicit sufficient threshold $2^{4\cdot2^{40}}$. The all-$n$ statement with inclusive endpoints (Conjecture 31) is not addressed.

## Prior work

The proof uses the classical product formula for the divisor-counting function and an elementary counting argument for squarefree integers in short intervals. A literature screen located no earlier complete proof of Conjecture 30; priority is not guaranteed.

## Verification and files

[Paper](paper.pdf) · [Lean](lean/) · [Verification](verification.md)

