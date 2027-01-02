# The two-nearest distance sum and three-point paths

**Source:** [Erdős–Fejes Tóth (1956), p. 189](https://www.renyi.hu/~p_erdos/1956-16.pdf#page=5); [archived copy](https://real.mtak.hu/200427/).\
**Status:** Proved for the two-neighbour sum and for three-point paths, the first open case of the path question.

## Statement and result

In a closed bounded Jordan-measurable planar set of positive area $T$, place $n$ distinct points. Write $a_i\le b_i$ for the distances from point $i$ to its two nearest distinct neighbours, counting ties. Let $S'_n$ be the supremum of $\sum_i(a_i+b_i)/2$, and $L_n^{(3)}$ the supremum of the shortest path length through any three of the points. Then

$$\lim_{n\to\infty}\frac{S'_n}{\sqrt n}=\sqrt{\frac{2T}{\sqrt3}},\qquad
\lim_{n\to\infty}\sqrt n\,L_n^{(3)}=2\sqrt{\frac{2T}{\sqrt3}}.$$

At each point shift a disk of radius $(a_i+b_i)/4$ away from its nearest neighbour by $(b_i-a_i)/4$. The disks have disjoint interiors, including in the case of ties. Applying L. Fejes Tóth's packing inequality on expanded squares and then Jordan approximation gives the upper bound. Separated triangular-lattice configurations give equality asymptotically. The shortest three-point path equals $\min_i(a_i+b_i)$. Paths with four or more vertices are not settled. Suprema avoid assuming attainment. Both limits vanish for infinite compact sets of Jordan content zero.

For the directed two-neighbour Riesz energy $E_s=\sum_i(a_i^{-s}+b_i^{-s})$, Jensen's inequality gives the sharp limit of the infimum ($s>0$), or supremum ($-1\le s<0$), of $n^{-1-s/2}E_s$: $2(2T/\sqrt3)^{-s/2}$.

## Prior work

The 1956 paper proves the one-neighbour result and leaves both assertions above open. Its path question cites Fejes Tóth (1953), p. 97, a related density formulation ([translated manuscript, p. 79](https://www.renyi.hu/~gfejes/Book.pdf#page=79)). [Heppes (1960)](https://real.mtak.hu/197713/1/cut_MATFIZ_10_1_1960_pp33_-_34.pdf) studies the different minimum-triangle-perimeter question. [Hardin–Saff–Vlasiuk (2021), §4.2](https://arxiv.org/abs/2010.11937v2) give qualitative nearest-neighbour energy asymptotics for negative exponents; [their positive-exponent paper (2024)](https://doi.org/10.1007/s00365-023-09641-5) also leaves the planar two-neighbour constant unevaluated. No earlier equivalent sharp result was found.

## Verification and files

[Lean](lean/main.lean) checks the shifted disks, localization, exact three-point path reduction and both asymptotic limits, and [the Riesz constants](lean/Riesz.lean). The Jordan hypothesis is expressed by finite inner and outer square content. The separation lower bound is proved by counting a global triangular lattice in disjoint inner squares. The sole published premise is the disk packing inequality (equation (4), p. 186; [Fejes Tóth, 1950, p. 64](https://acta.bibl.u-szeged.hu/13588/1/math_012_pars_a_062-067.pdf#page=3)).
