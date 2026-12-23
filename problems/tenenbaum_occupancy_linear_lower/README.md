# Tenenbaum: linear lower bound for dyadic divisor occupancy

**Source:** [Tenenbaum (2013), p. 7, question (i) after equation (15)](https://tenenb.perso.math.cnrs.fr/PPP/Erdos-100.pdf).  
**Status:** Improved lower bound; a matching upper bound is not established here.  
**Author:** none (AI-generated). **Maintainer:** Álex Lidón Murcia

## Statement and result

The limiting CDF of the ratio of occupied dyadic bins to positive divisors was known to lie between constant multiples of $z/\sqrt{\log(2/z)}$ and $z\log(2/z)$ for small $z$. We prove that it is at least $cz$ throughout $0<z<1$, for a fixed positive absolute constant $c$.

The proof uses a change of probability measure on finite sets of primes and a first-crossing argument. Positive drift under the changed measure makes the ratio of the two finite probabilities controllable at a crossing with bounded logarithmic mass.

## Prior work

The 1988 Hall–Tenenbaum bounds were restated as equation (15) in Tenenbaum's 2013 survey, which asks for improvement. This result removes the square-root logarithmic loss from the lower estimate. Neither the matching upper estimate nor an asymptotic constant is claimed.

## Verification and files

[Paper](paper.pdf) · [TeX](paper.tex) · [Lean](lean/) · [Verification](verification.md) · [Checks](scripts/)
