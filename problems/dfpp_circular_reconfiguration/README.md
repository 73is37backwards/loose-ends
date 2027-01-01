# Robust circle colourings and single-vertex recolouring

**Source:** [Zhou, §4.3, Lemma 4.5](https://hexagonmath.org/pdf/2611.00619v1#page=11) and the [circle-colouring problem](../dfpp_nearly_ramsey_triangles/).\
**Status:** Proved; checked in Lean.

## Statement and result

For rational circular patterns, robust avoidance is possible exactly when a legal colour word can reach its cyclic shift by single-vertex recolourings. For unordered four-gap lists containing $1/2$, the nearly-Ramsey lists are exactly those with a $1/4$ gap and four more: $(1,2,4,7)/14$, $(1,2,5,8)/16$, $(1,2,9,12)/24$ and $(2,3,7,12)/24$. This does not classify fixed cyclic orders or arbitrary quadrilaterals.

## Prior work

Zhou’s Lemma 4.5 gives the path-to-colouring direction for symmetric relations. The reverse implication and the stated half-gap classification are the contributions here.

## Verification and files

[Archived paper](https://github.com/73is37backwards/loose-ends/blob/fe60fc6a7b565488b662e4ff084632d71a43ce5a/problems/dfpp_circular_reconfiguration/paper.pdf) · [Lean](lean/) · [Checks](scripts/)
