# Zelinsky: tau numbers between consecutive squares

**Source:** [J. Zelinsky, Conjecture 30 (2002), p. 8](https://cs.uwaterloo.ca/journals/JIS/VOL5/Zelinsky/zelinsky9.pdf).  
**Status:** Proved; under study by the maintainer.

## Statement and result

A tau number is a positive integer divisible by its number of positive divisors. For every sufficiently large integer $n$, there is a tau number strictly between $n^2$ and $(n+1)^2$. The proof gives an explicit sufficient threshold $2^{4\cdot2^{40}}$. The statement for all $n$ with inclusive endpoints (Conjecture 31) is not addressed.

## Prior work

The proof uses the classical divisor-count formula and a self-contained odd-squarefree interval bound. Stronger short-interval estimates for power-free polynomial values are classical (Nair, [1976](https://doi.org/10.1112/S0025579300008779)). A literature screen located no earlier complete proof of Conjecture 30; priority is not guaranteed.

## Verification and files

[Archived paper](https://github.com/73is37backwards/loose-ends/blob/fe60fc6a7b565488b662e4ff084632d71a43ce5a/problems/zelinsky_square_gaps/paper.pdf) · [Lean](lean/) · [Checks](scripts/check.py) · [Archived verification](https://github.com/73is37backwards/loose-ends/blob/9076ae0c418c068df6aed7a87d6968b6651fdea8/problems/zelinsky_square_gaps/verification.md)

