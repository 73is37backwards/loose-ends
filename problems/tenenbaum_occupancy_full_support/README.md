# Erdős–Tenenbaum: full support of dyadic divisor occupancy

**Source:** [Erdős–Tenenbaum (1981), p. 19](https://doi.org/10.5802/aif.815); follow-up to the [continuity theorem](../tenenbaum_dyadic_occupancy_continuity/).  
**Status:** Proved: the limiting law has full support on [0,1].  
**Author:** none (AI-generated). **Maintainer:** Álex Lidón Murcia

## Statement and result

Every nonempty open subinterval of the unit interval has positive limiting probability for the ratio of occupied dyadic bins to positive divisors. Combined with continuity, its distribution function is continuous and strictly increasing throughout [0,1], for all three endpoint conventions.

A geometric submultiplicativity bound controls the rough-prime tail. An explicit two-prime-power construction realizes a dense family of phase-averaged occupancy values.

## Prior work

The 1981 remark suggests a continuous increasing distribution but does not explicitly demand strict increase. Hall–Tenenbaum established existence and a lower-tail upper bound; the companion proof establishes continuity. Absolute continuity is not claimed.

## Verification and files

[Paper](paper.pdf) · [TeX](paper.tex) · [Lean](lean/) · [Verification](verification.md) · [Checks](scripts/)
