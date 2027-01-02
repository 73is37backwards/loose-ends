# Tenenbaum: linear lower bound for dyadic divisor occupancy

**Source:** [Tenenbaum (2013), p. 7, question (i) after equation (15)](https://tenenb.perso.math.cnrs.fr/PPP/Erdos-100.pdf).\
**Status:** Proved. Improved lower bound; the matching upper bound is established in the [follow-up](../tenenbaum_occupancy_linear_upper/).

## Statement and result

The limiting CDF of the ratio of occupied dyadic bins to positive divisors was known to lie between constant multiples of $z/\sqrt{\log(2/z)}$ and $z\log(2/z)$ for small $z$. We prove that it is at least $cz$ throughout $0<z<1$, for a fixed positive absolute constant $c$.

The proof uses a change of probability measure on finite sets of primes and a first-crossing argument. Positive drift under the changed measure makes the ratio of the two finite probabilities controllable at a crossing with bounded logarithmic mass.

## Prior work

The 1988 Hall–Tenenbaum bounds were restated as equation (15) in Tenenbaum's 2013 survey, which asks for improvement. This result removes the square-root logarithmic loss from the lower estimate. The companion [upper-bound proof](../tenenbaum_occupancy_linear_upper/) determines the order of magnitude; no asymptotic constant is claimed.

## Verification and files

The [discharged-input theorem](../tenenbaum_occupancy_linear_upper/lean/DischargedInputs.lean) proves the arithmetic CDF lower bound with quantitative reciprocal Mertens as its sole remaining premise. The Uyar estimates are ported with attribution in the [continuity development](../tenenbaum_dyadic_occupancy_continuity/); the small-ratio premise follows from the model upper bound.

[Archived paper](https://github.com/73is37backwards/loose-ends/blob/fe60fc6a7b565488b662e4ff084632d71a43ce5a/problems/tenenbaum_occupancy_linear_lower/paper.pdf) · [Lean](lean/) · [Archived verification](https://github.com/73is37backwards/loose-ends/blob/9076ae0c418c068df6aed7a87d6968b6651fdea8/problems/tenenbaum_occupancy_linear_lower/verification.md) · [Checks](scripts/)
