# Steinerberger §15: one optimal sequence on the sphere

**Source:** Stefan Steinerberger, Some Open Problems, March 31, 2026 revision, §15, p. 18 (second construction question). The original address no longer resolves; this [Wayback Machine copy](https://web.archive.org/web/20250520163530/https://faculty.washington.edu/steinerb/openproblems.pdf) dates from 20 May 2025, so it is an earlier revision than the one cited.\
**Status:** Proved; one explicit all-prefix sequence for all $0<\alpha<2$, with optimal-order separation and covering radius. The separate greedy question remains outside the result.

## Statement and result

We construct a single explicit injective sequence $(p_k)$ of points on the unit sphere $S^2$ such that, for every $0<\alpha<2$, some $C_\alpha>0$ satisfies
$$0\leq\frac{2^{\alpha+1}}{\alpha+2}N^2-\sum_{i,j<N}\lVert p_i-p_j\rVert^\alpha\leq C_\alpha N^{1-\alpha/2}$$
for every $N\geq 1$. For $\alpha=1$ the deficit from $4N^2/3$ is $O(\sqrt N)$, the optimal order. This answers the second construction question in §15. It also implies optimal $L^2$ spherical cap discrepancy of every prefix by the published Stolarsky invariance principle. The same sequence works for all exponents; no numerical tolerance or randomized choice is involved. Additionally, every nonempty prefix has minimum separation at least $c/\sqrt N$ and covering radius at most $C/\sqrt N$ for fixed positive constants $c,C$ independent of $N$.

## Prior work

Beltrán, Marzo and Ortega-Cerdà [proved the optimal bound for explicit fixed-size configurations](https://arxiv.org/abs/2609.27708v1) (September 2026). Their method and associated formalization use moment cancellation and fourth-order estimates; they do not construct one infinite sequence with every prefix optimal. Classical tent-transformed digital nets and area charts are related ingredients. Our contribution is the nested construction: shifted and folded digit reversal on six smooth equal-area charts gives exact symmetric parameter quadrature in every aligned block. A finite-energy seminorm argument then controls all prefixes. See the [Archived priority record](https://github.com/73is37backwards/loose-ends/blob/9076ae0c418c068df6aed7a87d6968b6651fdea8/problems/steinerberger_sphere_sequence/notes/priority.md) for precise distinctions, including recent nested spherical designs.

## Verification and files

The [archived paper](https://github.com/73is37backwards/loose-ends/blob/fe60fc6a7b565488b662e4ff084632d71a43ce5a/problems/steinerberger_sphere_sequence/paper.pdf), [Lean](lean/main.lean) and [Archived verification record](https://github.com/73is37backwards/loose-ends/blob/9076ae0c418c068df6aed7a87d6968b6651fdea8/problems/steinerberger_sphere_sequence/notes/verification.md) prove the actual ordered-pair energy inequality and injectivity in $S^2$, not a surrogate model. The exact [digital checker](scripts/check_sequence.py) exercises independent finite arithmetic and deliberately wrong variants; optional floating-point energies are diagnostic only. The development includes [supporting sphere-measure and negative-type lemmas](lean/Support) retained from a separately checked earlier development.
