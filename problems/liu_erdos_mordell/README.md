# Two refinements of the Erdős–Mordell inequality

**Source:** [Jian Liu (2022), Conjectures 4.1 and 4.3, p. 151](https://ijgeometry.com/wp-content/uploads/2022/06/9-134-152.pdf).\
**Status:** Already known; proved again here and checked in Lean. Zixuan He (10 December 2026) proved the two bounds equivalent and gave a strict counterexample; this proof treats an explicit family of right triangles.

## Statement and result

Liu proposed two stronger lower bounds for the ratio of the sum of distances from an interior point to a triangle's vertices to the sum of distances to its three side lines. The bounds coincide by the exradius formulas. Both fail throughout the family $A=(0,0)$, $B=(1,0)$, $C=(1,t)$ for every real $t\ge7$. With $\varepsilon=1/(1000t^2)$ and $P=(\varepsilon/2)A+(\varepsilon/2)B+(1-\varepsilon)C$, the ratio is strictly below $2+51/(100t^2)$ while both proposed bounds exceed it.

## Prior work

The conjectures strengthen the classical Erdős–Mordell inequality, which remains valid. The counterexample does not address the other conjectures in Liu's paper. [He (10 December 2026)](https://worldresearchstate.com/research/papers/WRS-P006786/v/1/), Section 6, had already shown that the two bounds coincide and that they fail at an explicit interior point. This page came later, on 23 December; it adds an explicit family of right triangles and the Lean proof.

## Verification and files

- [Archived paper](https://github.com/73is37backwards/loose-ends/blob/fe60fc6a7b565488b662e4ff084632d71a43ce5a/problems/liu_erdos_mordell/paper.pdf)
- [Lean proof](lean/main.lean) — a full family of nondegenerate triangles, explicit interior points, distance-to-line formula and both strict inequalities; equivalence of the two bounds.
- [Independent check](scripts/verify.py) · [Archived verification record](https://github.com/73is37backwards/loose-ends/blob/9076ae0c418c068df6aed7a87d6968b6651fdea8/problems/liu_erdos_mordell/verification.md).
