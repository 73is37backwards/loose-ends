# O’Neill–Spiro Conjecture 1: the unique minimum for a convex geometric matching

**Status:** Proved, including uniqueness, and checked in Lean 4.

Take $n$ cyclically ordered vertices in strictly convex position. Two $r$-edges form $M_1^{(r)}$ if they are geometrically disjoint, meaning that their convex hulls are disjoint. A saturated family contains no such pair; adding any missing $r$-edge creates one.

[O’Neill and Spiro, *Saturation problems in convex geometric hypergraphs*](https://doi.org/10.1016/j.ejc.2023.103702), Conjecture 1, proposed the eventual exact value and uniqueness of their construction. That construction comprises every $r$-edge through a pivot $v_0$ and all $r$-edges containing one of the pairs $v_j,v_{-r+i}$ for $1\le j\le i\le r-1$, with the indices taken in cyclic order.

**Result.** For all $r\ge3$ and $n\ge2r^5$ it is saturated and is the unique smallest family up to rotation. The exact size is

$$\binom nr-\binom{n-r}{r}-(r-1)\binom{n-r-1}{r-1}.$$

No optimality of the polynomial threshold is claimed. This is separate from the [refutation of Conjecture 2](../oneill_spiro_s3).

## Proof sketch

1. The saturated families are exactly the $r$-edges hitting an odd cycle of specified arc windows, using the classification in Theorem 3.2 of the original paper.
2. Count the missing edges by the unique gap between two chosen consecutive vertices that contains a whole core window. This gives an exact binomial-sum formula in the window lengths.
3. Two opposite unit transfers between widths strictly reduce the mean size if both transfers remain admissible. Large cores therefore reduce to consecutive ones; their exact sizes increase with the core parameter. A minimizing small core must have all but one width bounded.
4. Among edges using the large open gap, the small region supplies a common pivot or a pair crossing it in an admissible position. Counting the pairs shows that a small core has a strictly larger contribution, and explicit error bounds give the threshold $2r^5$.

## Lean

The main theorem, `ConvexMatching.oneill_spiro_conjecture1`, asserts that the original family is saturated, has the displayed cardinality, and minimizes the cardinality among all saturated families, with equality only for its rotations. The classification and both short-core estimates are proved within the development, not imported as assumptions. Only the standard axioms `propext`, `Classical.choice`, and `Quot.sound` are used.

| File | Contents |
|---|---|
| [classification.lean](lean/classification.lean) | Saturation is equivalent to hitting an odd cycle of arc windows |
| [widths.lean](lean/widths.lean), [canonical.lean](lean/canonical.lean) | Width realization, rotations, and identification with the original construction |
| [count.lean](lean/count.lean) | Exact cardinality obtained by counting omitted gaps |
| [residual.lean](lean/residual.lean), [short_core.lean](lean/short_core.lean), [short_core_adapter.lean](lean/short_core_adapter.lean) | Geometry and estimates for the bounded small region |
| [optimizer.lean](lean/optimizer.lean) | Strict exchange, consecutive cores, and the threshold comparison |
| [integration.lean](lean/integration.lean), [main.lean](lean/main.lean) | The unconditional minimum and uniqueness theorem |

Build with `lake build problems.oneill_spiro_matching.lean.main`.

## Prior and independent work

[O’Neill–Spiro, arXiv:2109.09931](https://arxiv.org/abs/2109.09931), Theorem 1.1, gives the asymptotic size for fixed $r$ and proves the exact statement for $r=3$ when $n>6$. Their Theorem 3.2 gives the structural classification used in the paper. The new argument supplies the exact count, the stricter exchange step and a uniform comparison proving optimality and uniqueness for every $r\ge3$ at the stated threshold. A search by the paper title, DOI, conjecture number and geometric matching terminology found no earlier solution in that generality.

[Paper (PDF)](paper.pdf) · [LaTeX source](paper.tex)

