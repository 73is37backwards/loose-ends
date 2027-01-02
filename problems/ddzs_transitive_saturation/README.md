# Transitive saturation below the ordered Ramsey bound

**Source:** [Damásdi–Dong–Scheucher–Zeng, Problem 24](https://doi.org/10.1016/j.ejc.2025.104236).\
**Status:** Refuted; both the smaller saturated colourings and the exact classical maximum are checked in Lean.

## Statement and result

Does the least order of a saturated transitive two-colouring avoiding a red $k$-vertex path and a blue $\ell$-vertex path equal the largest avoiding order? No: for $(k,\ell)=(5,5)$ there is a saturated colouring on 19 vertices, against a maximum of 20. The strict separation holds for all $k,\ell\ge5$, with a saturated colouring of order $\binom{k+\ell-4}{k-2}-\binom{k+\ell-10}{k-5}$. [Problem 24](https://arxiv.org/pdf/2312.01223v3#page=21) uses the vertex-order binomial, although §1.4 counts edges; five-vertex paths have three edges. With the earlier edge convention the printed formula is also false: order 2 cannot be saturated for two forbidden three-edge paths. No exact minimum or planar realization is claimed.

## Prior work

The classical maximum follows by the argument of [Moshkovitz–Shapira, §2.1](https://arxiv.org/pdf/1206.4001v1#page=8), written there for paths of equal length: count the ideals of incoming path labels. It is attained by the classical concatenation construction. The contribution here is the construction of smaller saturated examples.

## Verification and files

Lean checks the smaller saturated colourings, the classical upper bound and attainment, and both readings of Problem 24 without external mathematical premises. The Python program checks the 19-vertex colouring and every line of the written certificate.

[Archived paper](https://github.com/73is37backwards/loose-ends/blob/fe60fc6a7b565488b662e4ff084632d71a43ce5a/problems/ddzs_transitive_saturation/paper.pdf) · [Lean](lean/) · [Checks](scripts/) · [19-vertex certificate](certificate.txt)
