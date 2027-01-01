# Eberhart's odd-polygon quadrisection conjecture

**Source:** C. Eberhart, [Revisiting the quadrisection problem of Jacob Bernoulli](https://arxiv.org/abs/1611.06658), Conjecture 1, §6 (2016; Forum Geometricorum 18 (2018), 7–16). The global conjecture was repeated in [A model for the space of convex quadrilaterals](https://arxiv.org/abs/2609.26961), §5 (September 2026).\
**Status:** Refuted; even finiteness fails for a convex odd-gon. The separate near-regular assertion remains open.

## Statement and result

The conjecture bounds the number of perpendicular equal-area quadrisections of any convex polygon with $2n+1$ vertices by $2n+1$. The following integer convex nonagon instead admits an injective open interval (infinitely many) of distinct unordered perpendicular line pairs, all dividing its area into four equal parts, refuting finiteness itself for convex odd-gons.

Its nine genuine vertices are

$$(12,3),(10,10),(3,12),(-6,12),(-12,6),(-12,-6),(-6,-12),(6,-12),(12,-6).$$

Its area is $504$. For every $-1/4<t<1/4$, the two lines $y=tx$ and $x=-ty$ give four parts of area $126$ each. The proof replaces a corner of a quarter-turn-symmetric octagon by a cut of the same area wholly within one quadrant.

## Prior work

The original 2016 conjecture and Eberhart's September 2026 restatement state an explicit global upper bound of $2n+1$ quadrisections for convex $(2n+1)$-gons; the 2026 preprint reports unsuccessful attempts at proof or disproof and associates infinitely many quadrisections with centrally symmetric even-gons such as the square.

The $2n+1$ upper-bound clause was already refuted by John Seamons, [*Two Exact Witnesses for Perpendicular Quadrisection*](https://doi.org/10.5281/zenodo.23462455) (Zenodo, 20 October 2026; concept DOI `10.5281/zenodo.23462454`), who exhibited a strictly convex integer pentagon with vertices $(0,-20), (14,0), (12,9), (-12,9), (-14,0)$ (area $514$) admitting at least $7$ perpendicular quadrisections (exceeding the conjectured bound $5$).

Our contribution here is an independent, elementary, Lean 4-formalized integer nonagon establishing a stronger failure: whereas Seamons proves the existence of at least seven quadrisections without determining their total number, our nonagon admits a continuum (an open real interval) of distinct perpendicular quadrisections, refuting finiteness itself for convex odd-gons. The separate near-regular assertion is not addressed. See the [Archived priority record](https://github.com/73is37backwards/loose-ends/blob/9076ae0c418c068df6aed7a87d6968b6651fdea8/problems/eberhart_quadrisection_nonagon/notes/priority.md) for primary sources and search limitations.

## Verification and files

The [illustrated paper (archived)](https://github.com/73is37backwards/loose-ends/blob/fe60fc6a7b565488b662e4ff084632d71a43ce5a/problems/eberhart_quadrisection_nonagon/paper.pdf), [Lean development](lean/main.lean), [Archived verification record](https://github.com/73is37backwards/loose-ends/blob/9076ae0c418c068df6aed7a87d6968b6651fdea8/problems/eberhart_quadrisection_nonagon/notes/verification.md) and [Archived independent audit](https://github.com/73is37backwards/loose-ends/blob/9076ae0c418c068df6aed7a87d6968b6651fdea8/problems/eberhart_quadrisection_nonagon/notes/independent-audit.md) contain the actual Lebesgue areas, a precise finite convex hull with exactly nine exposed vertices, and an infinite family of genuine geometric quadrisections. The independent [rational checker](scripts/verify_nonagon.py) provides supplemental tests. [A build script](scripts/check.py) recompiles the Lean modules from a clean copy and rejects any printed axiom beyond the three standard ones; [audit.lean](scripts/audit.lean) checks the same for every declaration of the five modules. No external mathematical premise is used.
