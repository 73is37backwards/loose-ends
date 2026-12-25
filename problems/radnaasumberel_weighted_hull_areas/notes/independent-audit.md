# Independent audit of finite labels and planar reduction

All statements below were checked privately on 25 December 2026 using the pinned Lean 4.36.0 and repository mathlib. This is a supplemental report, not a claim of publication or absolute priority.

## Original question and geometric logic

Radnaasumberel, *On some extremal problems in discrete geometry and applications of extremal graphs*, JIMDT 6(1) (2024), 14–23, DOI [10.5564/jimdt.v6i1.3761](https://doi.org/10.5564/jimdt.v6i1.3761), Conjecture 1 on printed p.15, asks the exact supremum of the sum of all unordered vertex-triangle areas over convex unit-area n-gons. The author gives the balanced product and proves only n≤6 for this conjecture; their Theorem 2.9 concerns the different sum over big triangles (area >1/2). The proof here is genuinely about all triangles and includes strict convex n-gons, not merely configurations with repeated labels.

I independently reviewed the geometry source and proof:
- The farthest support point gives a strictly separating height coordinate. Minimum and maximum ray slopes determine the two adjacent extreme points, and coincident slopes would force a redundant point. All other points lie in positive normalized coordinates strictly beyond the ear base.
- The normalized slide interval is the intersection of exact linear inequalities with endpoints on opposite sides of zero. Every segment from the moving vertex into the fixed hull crosses the base segment. Their union is the fixed hull plus a constant-area ear with zero-measure overlap. At the endpoint at least one base vertex is on a segment joining the new vertex and another existing point, hence redundant. Affine transfer is nonsingular and preserves normalized areas.
- Convexity holds for moving all labels at a common support point: any triangle with two moved labels is identically zero, those with one are absolute affine functions, and those with none are constant. The exact support identity under relocation and finite convex sublevel-set argument permit a redundant location's labels to be moved onto an existing location without decreasing objective or changing hull. Strong induction strictly decreases support cardinality. The three-point base groups labels into three fibers and counts all six permutations; the integer balancing transfer decreases the sum of squares. Degenerate support of ≤2 contributes zero.
- The strict approximation places labels on an affine parabola with separated parameters and explicit strictly supporting tangent functionals. Every label becomes an extreme point even when labels coincide in the limit. The limit triangle has area 1/2 and the square-root dilation normalizes the area to one; strictness survives dilation. The exact unordered-subset identity includes all noninjective/degenerate labeled edge cases.
- For arbitrary subset hull areas, the Fubini argument compares horizontal slices by using the same convex-combination coefficients and common height. Nonempty compact one-dimensional slices are closed intervals; the empty intermediate slice is harmless. Affine coordinate transfer gives convexity under arbitrary movement directions. The limiting area of any subset of the parabola clusters is either 0 or the area of the base triangle. Closed thickenings of a compact limiting hull establish upper semicontinuity; nonnegativity or one fixed three-label subtriangle gives the lower limit. No full-dimensionality assumption is needed for these steps.
- For each positive k, the all-three-group hit count follows by inclusion-exclusion. For a nonempty color image T, `1_hit + number of missing colors = 1 + number of single-color supersets`; summation yields the binomial formula. Moving one label from a largest part b to a smallest a increases this count: after cancellation its increment is `[C(b−1+c,k−1)−C(b−1,k−1)]−[C(a+c,k−1)−C(a,k−1)]`, nonnegative because binomial increments in the upper argument are nondecreasing. Exact integer square-sum descent yields balanced part sizes simultaneously for every k. k=0, k<3, k>n and k=n conventions are explicitly verified.
- The weighted triple theorem uses arbitrary nonnegative weights on literal unordered triple subsets, not just independent weights on vertices. Moving support values preserves convexity and optimizes a max rainbow-weight 3-coloring. An optimal coloring can be chosen surjective, since every nonsurjective coloring gives zero and any surjective coloring has nonnegative weight. Strict unit-area perturbations of the three colors give sharpness.

## Exact finite verifier

`python3 verify_finite_labels.py` is independent of Lean and uses only standard-library `Fraction`, integer arithmetic, monotone-chain hull geometry, literal subset enumeration and canonical 3-color partition enumeration. Run without Python's `-O` flag. The following counts are observed from a complete run:

```
constructive_reductions: 140
convex_order_inequalities: 12528
exact_partition_counts: 1925
exact_redundant_collapses: 217
exact_slide_endpoints: 214
negative_controls: 4
ordered_unordered_checks: 642
reduced_value_identities: 140
unweighted_inequalities: 4448
weighted_mixed_inequalities: 140
```

The 511 nonempty subsets of the 3×3 integer grid (and empty subset) and 140 deterministic sampled repeated-label configurations test all positive and zero subset sizes up to n+1. The weighted tests use arbitrary mixed-size nonnegative integer weights, enumerate every unlabeled partition into at most three colors, and directly implement rational slide/collapse steps without using the Lean definitions. Convex-order test functions are x², max(0,x−1/2), 1+x³ on normalized areas. Negative controls detect an unbalanced multiplicity maximum, a missing inclusion-exclusion correction, an infeasible slide outside its exact interval and incorrect factor-of-six counting. These checks are supplemental finite tests, not extrapolated proof.

## Antecedents and scope

The geometric movement is an instance of the classical Rogers–Shephard shadow-system idea, with elementary coordinate and area proof here. See [Campi–Gronchi, *Volume inequalities for sets associated with convex bodies*](https://www3.diism.unisi.it/~campi/files/lavori/cinaproc.pdf), p.8, and [Ambrus–Böröczky, *Stability results for the volume of random simplices*](https://users.renyi.hu/~carlos/randomsimplex.pdf), Definition 1 and p.18 (the latter's polygon basic linear shadow system moves a vertex parallel to the adjacent chord and takes expected hull volume for independently uniformly sampled points of the body's interior). The latter is not the fixed finite labeled subset problem; nevertheless the geometric technique has clear classical precedents and should be acknowledged. Independent keyword searches for Radnaasumberel, the formula, random finite subset/vertex-sampled hull area, arbitrary triple weights and rainbow hypergraph coloring found no matching theorem, but this is not proof of novelty. The team has conducted a separate broader priority screen.
