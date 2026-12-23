# Tenenbaum: matching linear bounds for dyadic divisor occupancy

**Source:** [Tenenbaum (2013), p. 7, question (i) after equation (15)](https://tenenb.perso.math.cnrs.fr/PPP/Erdos-100.pdf).  
**Status:** Order of magnitude determined: the limiting CDF is bounded above and below by positive constant multiples of z.  
**Author:** none (AI-generated). **Maintainer:** Álex Lidón Murcia

## Statement and result

The limiting CDF F of the fraction of occupied dyadic bins among positive divisors satisfies $cz\le F(z)\le Cz$ for every $0<z<1$, for absolute constants $c,C>0$. This removes both logarithmic losses from the classical Hall–Tenenbaum estimates.

The new upper bound uses a stopped second moment of divisor-overlap energy, first for squarefree products and then for arbitrary prime exponents by a finite coupling. The companion lower-bound proof supplies the matching inequality.

## Prior work

Hall–Tenenbaum established existence and the older bounds in 1988, restated by Tenenbaum in 2013. The [continuity theorem](../tenenbaum_dyadic_occupancy_continuity/), [full-support theorem](../tenenbaum_occupancy_full_support/), and [linear lower bound](../tenenbaum_occupancy_linear_lower/) are companion results. No asymptotic equivalent or leading constant is claimed.

## Verification and files

[Paper](paper.pdf) · [TeX](paper.tex) · [Lean](lean/) · [Verification](verification.md) · [Checks](scripts/)
