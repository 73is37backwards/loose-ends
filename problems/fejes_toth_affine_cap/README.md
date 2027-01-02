# Fejes Tóth's affine cap inequality

**Source:** [L. Fejes Tóth, *Lagerungen* (1953), Chapter V §12](https://www.renyi.hu/~gfejes/Book.pdf#page=123), final paragraph, author-hosted English manuscript, p. 123.\
**Status:** Proved; sharp affine area and quadric optimizer for every admissible positive volume pair.

## Statement and result

Let $E$ be any planar convex body, $K$ its convex hull with a point off the base plane, and $S$ a convex body with $E\subseteq S\subseteq K$. The question maximizes the cap’s affine area $\Omega$ over all such pairs with fixed volumes $W=|K|$ and $V=|S|$ (the flat base contributes zero). For every $0<V\le W$, the exact maximum of the squared area is

$$\Omega^2=12\pi\left(\sqrt{W(W-V)}-(W-V)\right).$$

For $V<W$, equality is attained by a quadric cap in a circular cone; uniqueness is not addressed. With unit base radius, write $H=3W/\pi$, $s=(1-V/W)^{-1/2}-1$. The extremizing radial height is $\frac{Hs(1-r^2)}{s+\sqrt{1+(s^2-1)r^2}}$ for $0\le r\le1$, a paraboloid at $s=1$. At $V=W$, the cone has zero affine area.

## Prior work

The source states the problem as unsolved, sketches the reduction to bodies of revolution and calls it “highly probable” that the extreme surface has degree two; the result confirms this. Its [planar analogue](https://www.renyi.hu/~gfejes/Book.pdf#page=39), where a conic arc is optimal in a triangle, is proved there (Chapter II §6). [Harris (2015), Theorem 8, p. 58](https://era.ed.ac.uk/server/api/core/bitstreams/a66eab4f-a28b-442a-8d4c-7427e7270640/content#page=59) proves a different relative affine isoperimetric inequality, without this cone-volume constraint. The second edition marks the problems solved since 1953 and does not mark this one. No earlier solution was found; the notes of the 1972 and 2023 editions were inaccessible.

## Verification and files

[Lean](lean/main.lean) checks the sharp bound and attaining quadric, including nonsmooth caps, actual volumes and the full-cone endpoint. Its two explicit geometric inputs are the classical Schwarz reduction ([Böröczky–Figalli–Ramos](https://www.renyi.hu/~carlos/Book-Brunn-Minkowski.pdf), Lemma 1.10.14, Theorems 8.C.2 and 8.9.10) and the generalized affine graph-curvature formula ([Ye, Lemma 2.1](https://arxiv.org/abs/1205.6145v4)). All new steps are formalized.
