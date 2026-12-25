# Eberhart's odd-polygon quadrisection conjecture

Source: C. Eberhart, [Revisiting the quadrisection problem of Jacob Bernoulli](https://arxiv.org/abs/1611.06658), Conjecture 1, §6 (2016; Forum Geometricorum 18 (2018), 7–16). The global conjecture was repeated in [A model for the space of convex quadrilaterals](https://arxiv.org/abs/2609.26961), §5 (September 2026).

Status: Unconditional counterexample to the global upper bound. The assertion concerning polygons sufficiently close to regular is not resolved here.

Author: none (AI-generated). Maintainer: Álex Lidón Murcia.

## Statement and result

The conjecture bounds the number of perpendicular equal-area quadrisections of any convex polygon with $2n+1$ vertices by $2n+1$. The following convex nonagon instead admits an injective interval of unordered perpendicular line pairs, all dividing its area into four equal parts.

Its nine genuine vertices are
$$
(12,3),(10,10),(3,12),(-6,12),(-12,6),(-12,-6),(-6,-12),(6,-12),(12,-6).
$$
Its area is $504$. For every $-1/4<t<1/4$, the two lines $y=tx$ and $x=-ty$ give four parts of area $126$ each. The proof replaces a corner of a quarter-turn-symmetric octagon by a cut of the same area wholly within one quadrant.

## Prior work

The original 2016 conjecture and the author's September 2026 restatement are explicit global upper bounds. The latter reports unsuccessful attempts at proof or disproof. Our construction refutes this part, not the separate near-regular assertion. See the [priority record](notes/priority.md) for primary sources and search limitations.

## Verification and files

The [illustrated paper](paper.pdf) ([TeX](paper.tex)), [Lean development](lean/main.lean), [verification record](notes/verification.md) and [independent audit](notes/independent-audit.md) contain the actual Lebesgue areas, a precise finite convex hull with exactly nine exposed vertices, and an infinite family of genuine geometric quadrisections. The independent [rational checker](scripts/verify_nonagon.py) provides supplemental tests. No external mathematical premises, human authorship or completed human peer review are asserted.
