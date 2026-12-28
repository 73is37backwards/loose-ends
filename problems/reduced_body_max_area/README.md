# The largest area of a planar reduced body

**Source:** [Scott Duke Kominers (2026), Section 7](https://arxiv.org/abs/2606.28612), after a [conjecture of Marek Lassak (2005)](https://doi.org/10.5486/PMD.2005.3159).  
**Status:** Solved; formalized in Lean.

## Statement and result

A convex body is *reduced* if every strictly smaller convex body has smaller minimal width. Lassak conjectured that a planar reduced body of minimal width $1$ has area at most $\pi/4$. Kominers found a counterexample and asked for the supremum $M$ of the areas and whether it is attained.

The answer is

$$M=\frac{\pi+\sqrt3}{6}\approx 0.81227,$$

and $M$ is not attained. In the written construction, explicit reduced bodies with area tending to $M$ converge to a regular hexagon of width $1$ intersected with the unit disc centred at one of its vertices; this limit is not reduced. It remains open whether every maximizing sequence has this limit, and nothing is claimed in higher dimensions.

## Prior work

[Lassak (2005)](https://doi.org/10.5486/PMD.2005.3159) proved the bound $\pi/4$ for reduced polygons. It is [Problem 3 in the survey by Lassak and Martini (2011)](https://doi.org/10.1016/j.exmath.2011.01.006). [Kominers (2026)](https://arxiv.org/abs/2606.28612) gave a reduced body of area $0.786215\ldots$; the lower bound here is larger, and the matching upper bound is new as far as the [Archived recorded searches](https://github.com/73is37backwards/loose-ends/blob/9076ae0c418c068df6aed7a87d6968b6651fdea8/problems/reduced_body_max_area/verification.md) show. Lassak's 1990 structure theory of planar reduced bodies is the starting point; the version that is needed is proved in the archived paper.

## Verification and files

- [main.lean](lean/main.lean): the complete theorem in Lean, that is, the strict upper bound for every planar reduced body and the optimality of the constant. No external result is assumed.
- [Archived paper](https://github.com/73is37backwards/loose-ends/blob/fe60fc6a7b565488b662e4ff084632d71a43ce5a/problems/reduced_body_max_area/paper.pdf): the mathematical argument, and a section on the formal proof and its certificates.

The following programs belong to an independent treatment of the same inequalities; the theorem does not depend on them.

- [far_bound.c](scripts/far_bound.c), with its [cases](scripts/far_cases.txt) and [results](scripts/far_results.txt): upper bound away from the expected optimum, in double precision with explicit discretization errors.
- [local_bound.cpp](scripts/local_bound.cpp): interval-arithmetic proof near the optimum.
- [check_construction.py](scripts/check_construction.py) and [check_supersolution.py](scripts/check_supersolution.py): independent tests of the lower bound and of the computed function, with negative controls.
- [Archived review record](https://github.com/73is37backwards/loose-ends/blob/9076ae0c418c068df6aed7a87d6968b6651fdea8/problems/reduced_body_max_area/verification.md), including the commands and what was not verified.
