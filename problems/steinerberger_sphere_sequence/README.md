# Steinerberger §15: one optimal sequence on the sphere

**Source:** Stefan Steinerberger, [Some Open Problems](https://faculty.washington.edu/steinerb/openproblems.pdf#page=18), March 31, 2026 revision, §15, p. 18 (second construction question).  
**Status:** Unconditional explicit solution of the all-prefix construction question, simultaneously for every distance power $0<\alpha<2$, and the same sequence has optimal-order separation and covering radius at every prefix. The separate greedy-sequence question is not asserted.

## Statement and result

We construct a single explicit injective sequence $(p_k)$ of points on the unit sphere $S^2$ such that, for every $0<\alpha<2$, some $C_\alpha>0$ satisfies
$$0\leq\frac{2^{\alpha+1}}{\alpha+2}N^2-\sum_{i,j<N}\lVert p_i-p_j\rVert^\alpha\leq C_\alpha N^{1-\alpha/2}$$
for every $N\geq 1$. For $\alpha=1$ the deficit from $4N^2/3$ is $O(\sqrt N)$, the optimal order. This answers the second construction question in §15. It also implies optimal $L^2$ spherical cap discrepancy of every prefix by the published Stolarsky invariance principle. The same sequence works for all exponents; no numerical tolerance or randomized choice is involved. Additionally, every nonempty prefix has minimum separation at least $c/\sqrt N$ and covering radius at most $C/\sqrt N$ for fixed positive constants $c,C$ independent of $N$.

## Prior work

Beltrán, Marzo and Ortega-Cerdà [proved the optimal bound for explicit fixed-size configurations](https://arxiv.org/abs/2609.27708v1) (September 2026). Their method and associated formalization use moment cancellation and fourth-order estimates; they do not construct one infinite sequence with every prefix optimal. Classical tent-transformed digital nets and area charts are related ingredients. Our contribution is the nested construction: shifted and folded digit reversal on six smooth equal-area charts gives exact symmetric parameter quadrature in every aligned block. A finite-energy seminorm argument then controls all prefixes. See the [Archived priority record](https://github.com/73is37backwards/loose-ends/blob/9076ae0c418c068df6aed7a87d6968b6651fdea8/problems/steinerberger_sphere_sequence/notes/priority.md) for precise distinctions, including recent nested spherical designs.

## Verification and files

The [archived paper](https://github.com/73is37backwards/loose-ends/blob/fe60fc6a7b565488b662e4ff084632d71a43ce5a/problems/steinerberger_sphere_sequence/paper.pdf), [Lean](lean/main.lean) and [Archived verification record](https://github.com/73is37backwards/loose-ends/blob/9076ae0c418c068df6aed7a87d6968b6651fdea8/problems/steinerberger_sphere_sequence/notes/verification.md) prove the actual ordered-pair energy inequality and injectivity in $S^2$, not a surrogate model. The exact [digital checker](scripts/check_sequence.py) exercises independent finite arithmetic and deliberately wrong variants; optional floating-point energies are diagnostic only. The development includes [supporting sphere-measure and negative-type lemmas](lean/Support) retained from a separately checked earlier development.
