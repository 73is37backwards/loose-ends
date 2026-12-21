# Robust circle colourings and single-vertex recolouring

**Status:** Proved and checked in Lean 4.

A colouring avoids a circular pattern *robustly* if it still avoids monochromatic copies after independently moving each point of a rotated copy by a sufficiently small amount.

For patterns whose offsets lie on a regular polygon, build a graph of legal colour words. Join two words when they differ at just one point. **Robust avoidance is possible exactly when a legal word can be joined to its one-position cyclic shift.** For the forward implication from a path to a colouring, Zhou's construction for symmetric relations already works with rotation invariance alone. The reverse implication uses the freedom to mix the colours of two nearby translates point by point. See [Zhou, §4.3, Lemma 4.5](https://hexagonmath.org/pdf/2611.00619v1#page=11).

## Four points with a diameter as a side

Consider four positive gaps summing to one, with a gap of $1/2$. The gaps may appear in any order in each copy. The list is nearly-Ramsey (robust avoidance is impossible with two colours) exactly when it also has a gap of $1/4$, or is one of these four lists up to sorting:

| Gaps | Common denominator |
| --- | ---: |
| $(1,2,4,7)$ | 14 |
| $(1,2,5,8)$ | 16 |
| $(1,2,9,12)$ | 24 |
| $(2,3,7,12)$ | 24 |

Doubling the circle collapses the diameter and reduces necessity to the [triangle classification](../dfpp_nearly_ramsey_triangles). Sufficiency uses sets of points whose colours no legal single-point move can change. One eight-point obstruction covers the whole $1/4$ family, including irrational gaps. The classification is for unordered lists with a diameter **as a side**, not fixed cyclic orders, diameter diagonals, or arbitrary quadrilaterals. Damásdi–Frankl–Pach–Pálvölgyi's Conjecture 4.1 concerns triangles, not this extension.

[Paper (PDF)](paper.pdf) · [LaTeX source](paper.tex) · [Lean sources](lean)

## Verification

Run the following from the repository root with its pinned Lean and Mathlib versions:

```sh
lake build problems.dfpp_circular_reconfiguration.lean.main
lake env lean .github/axioms.lean
python3 problems/dfpp_circular_reconfiguration/scripts/check_frozen.py
```

- [`criterion.lean`](lean/criterion.lean): `PiecewiseRamsey.rational_reconfiguration_criterion` handles arbitrary rotation-invariant relations and palettes.
- [`orbit_metric.lean`](lean/orbit_metric.lean): `PiecewiseRamsey.chord_rational_families_near_iff_no_cyclic_path` gives the binary rational-family criterion with Euclidean chord distance.
- [`main.lean`](lean/main.lean): `PiecewiseRamsey.half_classification_chord` gives the complete half-gap classification. Its hypotheses sort the three gaps other than $1/2$.
- [`frozen_small.lean`](lean/frozen_small.lean), [`frozen_24_a.lean`](lean/frozen_24_a.lean), and [`frozen_24_b.lean`](lean/frozen_24_b.lean): the five finite obstructions used in the proof. Large certificates are split into [small kernel checks](lean/cert24).
- [`check_frozen.py`](scripts/check_frozen.py): independent enumeration reproducing the paper's counts; not needed by Lean. It also checks that discarding valid gap orders in the octagon changes the result.

The proof credits the known path-to-colouring construction. Searches did not identify an earlier proof of the full criterion or of the half-gap classification; this is not a priority guarantee.
