# Zelinsky: relative density of primitive tau numbers

**Source:** [J. Zelinsky, Conjecture 36 (2002), p. 10](https://cs.uwaterloo.ca/journals/JIS/VOL5/Zelinsky/zelinsky9.pdf).  
**Status:** Proved.

## Statement and result

A tau number is a positive integer divisible by its number of divisors. A primitive tau number cannot be obtained from a smaller tau number by multiplying by arbitrary new distinct prime powers of fixed positive exponents, in Zelinsky's generator sense. If $PT(x)$ counts primitive tau numbers and $T(x)$ counts all tau numbers at most $x$, then $PT(x)/T(x)\to0$.

## Prior work

The prime-support characterisation of primitive tau numbers is recorded in [OEIS A235524](https://oeis.org/A235524) (2014). The proof applies its necessary direction and classical prime-counting bounds to establish the limit. A literature screen located no earlier explicit proof of Conjecture 36; priority is not guaranteed.

## Verification and files

[Archived paper](https://github.com/73is37backwards/loose-ends/blob/fe60fc6a7b565488b662e4ff084632d71a43ce5a/problems/zelinsky_primitive_density/paper.pdf) · [Lean](lean/) · [Archived verification](https://github.com/73is37backwards/loose-ends/blob/9076ae0c418c068df6aed7a87d6968b6651fdea8/problems/zelinsky_primitive_density/verification.md)
