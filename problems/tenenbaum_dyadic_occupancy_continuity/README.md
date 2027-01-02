# Erdős–Tenenbaum: continuity of dyadic divisor occupancy

**Source:** [Erdős–Tenenbaum (1981), p. 19](https://www.numdam.org/articles/10.5802/aif.815/); [Tenenbaum (2013), p. 7, question (ii) after (15)](https://tenenb.perso.math.cnrs.fr/PPP/Erdos-100.pdf).\
**Status:** Proved; global continuity.

## Statement and result

Count the positive divisors of an integer and the dyadic intervals containing at least one divisor. The distribution of the ratio of these counts, as the integer ranges over longer initial intervals, has a continuous limiting distribution function. In particular, the arithmetic level counts converge at every real threshold, with no atoms at any threshold. The same law holds for both half-open endpoint conventions and for open bins.

The proof identifies the limiting random variable using independent geometric prime exponents. A shifted divisor-ratio estimate gives strict decrease when an absent prime is inserted, and an antichain argument excludes every positive atom.

## Prior work

Hall–Tenenbaum established the existence of the limiting distribution and its lower-tail bound in 1988, and Tenenbaum proved continuity at 1 in 2013. [Uyar (29 November 2026)](https://github.com/lefttosolve2/open-math-agents/pull/70194) proved the smooth-part approximation and existence of the limit in Lean; the [3 December deposit](https://doi.org/10.5281/zenodo.24765141) also records the bound $O(z\log(2/z))$ for small ratios. The global continuity question is separate from the already-refuted original Erdős problem 448, and from strict increase, which is established in the [full-support follow-up](../tenenbaum_occupancy_full_support/). The [linear lower-bound follow-up](../tenenbaum_occupancy_linear_lower/) improves the older quantitative estimate; the [matching-bounds follow-up](../tenenbaum_occupancy_linear_upper/) determines the sharp order at zero.

## Verification and files

Lean's remaining premise is quantitative reciprocal Mertens (Rosser–Schoenfeld, 1962, (3.17), (3.20)). [Uyar's collision and mixing proofs](https://github.com/lefttosolve2/open-math-agents/blob/2eefaff2d7d5b6f94cfb45cd7b00525ccbf8adcb/proofs/Erdos448.erdos_448.variants.hall_tenenbaum_distribution.lean) are now ported with attribution (including contributions by @deepqntm, @marcusbuffett and @amp2600) in [UyarPort.lean](lean/UyarPort.lean) and connected to the arithmetic statistic in [UyarDischarge.lean](lean/UyarDischarge.lean). The companion [matching bounds](../tenenbaum_occupancy_linear_upper/lean/DischargedInputs.lean) discharge the small-ratio premise via the model upper bound, without assuming continuity. The headline theorem is `tenenbaum_occupancy_continuity_real_proved`.

[Archived paper](https://github.com/73is37backwards/loose-ends/blob/fe60fc6a7b565488b662e4ff084632d71a43ce5a/problems/tenenbaum_dyadic_occupancy_continuity/paper.pdf) · [Lean](lean/) · [Archived verification](https://github.com/73is37backwards/loose-ends/blob/9076ae0c418c068df6aed7a87d6968b6651fdea8/problems/tenenbaum_dyadic_occupancy_continuity/verification.md) · [Checks](scripts/)
