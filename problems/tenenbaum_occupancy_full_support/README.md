# Erdős–Tenenbaum: full support of dyadic divisor occupancy

**Source:** [Erdős–Tenenbaum (1981), p. 19](https://doi.org/10.5802/aif.815); follow-up to the [continuity theorem](../tenenbaum_dyadic_occupancy_continuity/).\
**Status:** Proved: the limiting law has full support on [0,1].

## Statement and result

Every nonempty open subinterval of the unit interval has positive limiting probability for the ratio of occupied dyadic bins to positive divisors. Combined with continuity, its distribution function is continuous and strictly increasing throughout [0,1], for all three endpoint conventions.

A geometric submultiplicativity bound controls the rough-prime tail. An explicit two-prime-power construction realizes a dense family of phase-averaged occupancy values.

## Prior work

The 1981 remark suggests a continuous increasing distribution but does not explicitly demand strict increase. Hall–Tenenbaum established existence and a lower-tail upper bound; the companion proof establishes continuity. Absolute continuity is not claimed.

## Verification and files

The [discharged-input theorems](../tenenbaum_occupancy_linear_upper/lean/DischargedInputs.lean) prove full support and strict increase using quantitative reciprocal Mertens as their sole remaining premise; Uyar collision and mixing are ported in the [continuity development](../tenenbaum_dyadic_occupancy_continuity/), and the small-ratio bound is proved from the model upper estimate.

[Archived paper](https://github.com/73is37backwards/loose-ends/blob/fe60fc6a7b565488b662e4ff084632d71a43ce5a/problems/tenenbaum_occupancy_full_support/paper.pdf) · [Lean](lean/) · [Archived verification](https://github.com/73is37backwards/loose-ends/blob/9076ae0c418c068df6aed7a87d6968b6651fdea8/problems/tenenbaum_occupancy_full_support/verification.md) · [Checks](scripts/)
