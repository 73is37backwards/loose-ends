# Nathanson: intersections of semigroup powers

**Source:** [Nathanson, Problem 10 (v3; Problem 8 in v2)](https://arxiv.org/abs/2604.04781v3).  
**Status:** Already known; proved again here and checked in Lean. Intrinsic characterization, published after TrureTuring.

## Statement and result

The required intersection property is equivalent to finiteness of the inclusion-minimal factorization supports for every element and exponent. The additional condition in Problem 10 is equivalent to the existence of an element with infinitely many ordered binary factorizations; its minimal supports can nevertheless be finite. The characterization also excludes two-sided cancellative semigroups. It is not a classification by isomorphism type.

## Prior work

The original paper supplies sufficient finite-representation conditions. The proof uses the classical bounded-size sunflower lemma; the finite-support characterization is the result here. TrureTuring independently published the same binary-fiber/minimal-support characterization in [PR #46403](https://github.com/the-omega-institute/trureturing/pull/46403) (22 December 2026, 00:36 UTC; merged 00:55 UTC), before our [PR #52](https://github.com/73is37backwards/loose-ends/pull/52) (11:03 UTC). The overlapping characterization is a later independent proof, not a priority claim.

## Verification and files

[Archived paper](https://github.com/73is37backwards/loose-ends/blob/fe60fc6a7b565488b662e4ff084632d71a43ce5a/problems/nathanson_product_intersections/paper.pdf) · [Lean](lean/) · [Archived technical notes and original checked sources](https://github.com/73is37backwards/loose-ends/tree/9076ae0c418c068df6aed7a87d6968b6651fdea8/problems/nathanson_product_intersections/notes)
