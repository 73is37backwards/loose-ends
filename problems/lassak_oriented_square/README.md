# Squares of prescribed orientation in convex bodies

**Source:** [Marek Lassak (2017), p. 23](https://doi.org/10.4064/cm6856-7-2016).  
**Status:** Proved, with the sharp constant.

## Statement and result

Every compact planar convex body of minimum width $w$ contains a square, with any prescribed side direction, of side $w\sqrt{2-\sqrt3}$. The factor is optimal: an equilateral triangle of altitude one, with sides at $15^\circ$ and $75^\circ$ to the prescribed direction, attains the bound.

## Prior work

[Eggleston (1959)](https://doi.org/10.1093/qmath/10.1.261) permits free choice of orientation, giving factor $4-2\sqrt3$. The proof uses the classical translation form of Helly's theorem and an elementary sharp estimate for triangles. Lassak's companion equilateral-triangle assertion already follows from the Blaschke–Steinhagen inradius bound; it is not claimed as a new independent result. No matching earlier proof of the fixed-orientation square bound was found in the sources screened; see [Archived verification](https://github.com/73is37backwards/loose-ends/blob/9076ae0c418c068df6aed7a87d6968b6651fdea8/problems/lassak_oriented_square/verification.md) for limitations.

## Verification and files

- [Archived paper](https://github.com/73is37backwards/loose-ends/blob/fe60fc6a7b565488b662e4ff084632d71a43ce5a/problems/lassak_oriented_square/paper.pdf): two-page geometric proof and sharp example.
- [Lean](lean/main.lean): full square theorem, including prescribed orientation and optimality, by a corresponding dual halfplane argument.
- [Independent checks](scripts/check_geometry.py): exact integer triangles, contact formula and a deliberately tightened constant.
- [Archived review record](https://github.com/73is37backwards/loose-ends/blob/9076ae0c418c068df6aed7a87d6968b6651fdea8/problems/lassak_oriented_square/verification.md).
