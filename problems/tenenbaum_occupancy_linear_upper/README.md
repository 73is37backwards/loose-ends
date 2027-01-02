# Tenenbaum: matching linear bounds for dyadic divisor occupancy

**Source:** [Tenenbaum (2013), p. 7, question (i) after equation (15)](https://tenenb.perso.math.cnrs.fr/PPP/Erdos-100.pdf).\
**Status:** Proved. Order of magnitude determined: the limiting CDF is bounded above and below by positive constant multiples of z.

## Statement and result

The limiting CDF F of the fraction of occupied dyadic bins among positive divisors satisfies $cz\le F(z)\le Cz$ for every $0<z<1$, for absolute constants $c,C>0$. This removes both logarithmic losses from the classical Hall–Tenenbaum estimates.

The new upper bound uses a stopped second moment of divisor-overlap energy, first for squarefree products and then for arbitrary prime exponents by a finite coupling. The companion lower-bound proof supplies the matching inequality.

## Prior work

Hall–Tenenbaum established existence and the older bounds in 1988, restated by Tenenbaum in 2013. The [continuity theorem](../tenenbaum_dyadic_occupancy_continuity/), [full-support theorem](../tenenbaum_occupancy_full_support/), and [linear lower bound](../tenenbaum_occupancy_linear_lower/) are companion results. No asymptotic equivalent or leading constant is claimed.

## Verification and files

Lean proves the upper estimate and identifies the arithmetic CDF from quantitative reciprocal Mertens alone. [DischargedInputs.lean](lean/DischargedInputs.lean) uses the ported Uyar estimates and the model upper bound to discharge the former small-ratio premise; the latter uses bounded Lipschitz convergence, not continuity of the CDF.

[Archived paper](https://github.com/73is37backwards/loose-ends/blob/fe60fc6a7b565488b662e4ff084632d71a43ce5a/problems/tenenbaum_occupancy_linear_upper/paper.pdf) · [Lean](lean/) · [Archived verification](https://github.com/73is37backwards/loose-ends/blob/9076ae0c418c068df6aed7a87d6968b6651fdea8/problems/tenenbaum_occupancy_linear_upper/verification.md) · [Checks](scripts/)
