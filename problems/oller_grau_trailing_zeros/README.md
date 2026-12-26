# Trailing zeros of factorials: square-free counterexample

**Source:** [Oller-Marcén–Grau, Conjecture 2 (2010), journal Conjecture 26 (2011)](https://arxiv.org/abs/1002.4175).  
**Status:** Refuted; checked in Lean.

## Statement and result

At square-free base $2310$ and exponent $2309$, the base-eleven digit sum is 25700. The exact defect is 2570 with the ordinary floor, or 2569 with nonterminating truncation. Both occupy two base-2310 digits, while the conjecture allows one.

## Prior work

Legendre’s formula and the source’s limiting coefficient are standard. This refutes the defect-length conjecture, not the distinct conjecture counting unequal digits. A literature screen located no matching earlier result within this scope; priority is not guaranteed.

## Verification and files

[Archived paper](https://github.com/73is37backwards/loose-ends/blob/fe60fc6a7b565488b662e4ff084632d71a43ce5a/problems/oller_grau_trailing_zeros/paper.pdf) · [Lean](lean/) · [Technical notes and original checked sources](notes/) · [Checks](scripts/)
