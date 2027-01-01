# Transitive saturation below the ordered Ramsey bound

**Source:** [Damásdi–Dong–Scheucher–Zeng, Problem 24](https://doi.org/10.1016/j.ejc.2025.104236).\
**Status:** Refuted; the smaller saturated colourings are checked in Lean, the maximum they are compared with is quoted.

## Statement and result

Does the least order of a saturated transitive two-colouring avoiding a red $k$-vertex path and a blue $\ell$-vertex path equal the largest avoiding order? No: for $(k,\ell)=(5,5)$ there is a saturated colouring on 19 vertices, against a maximum of 20. The strict separation holds for all $k,\ell\ge5$. No exact minimum or planar realization is claimed.

## Prior work

The largest avoiding order is classical and quoted from the source; it is not formalized here. The contribution here is the construction of smaller saturated examples.

## Verification and files

Lean checks the smaller saturated colourings. The Python program checks the 19-vertex colouring and every line of the written certificate.

[Archived paper](https://github.com/73is37backwards/loose-ends/blob/fe60fc6a7b565488b662e4ff084632d71a43ce5a/problems/ddzs_transitive_saturation/paper.pdf) · [Lean](lean/) · [Checks](scripts/) · [19-vertex certificate](certificate.txt)
