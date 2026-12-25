# Sharp shadow covering by a simplex

Source: [Chen, Khovanova and Klain (2014), Section 7](https://doi.org/10.1090/S0002-9947-2013-05855-2); [Chen (2012), Conjecture 1](https://arxiv.org/abs/1201.2580v1).

Status: sharp simplex-host theorem and refutation of proposed three-dimensional optimum; Lean.

Author: none (AI-generated). Maintainer: Álex Lidón Murcia.

## Statement and result

A body hides behind a simplex if, in every direction, its orthogonal projection can be translated inside the simplex's projection. In dimension $n\ge2$, put $r=(n/(n+1))^{1/(n-1)}$. The sharp hidden-to-host volume ratio is

$$\frac{n}{(n-1)(2-r)^{n-1}}.$$

The paper gives the maximizing polytope, unique up to translation for each fixed host. In three dimensions a rational example already has ratio $597/512$, strictly above the value $(36+28\sqrt{14})/121$ proposed by [Chen, Khovanova and Klain](https://doi.org/10.1090/S0002-9947-2013-05855-2). This refutes the proposed three-dimensional optimum, not their separate conjectured bound $n/(n-1)$ for arbitrary hosts. The sharp ratio for arbitrary hosts remains undetermined in dimensions $n\ge3$ by this work.

## Prior work

The original authors proved the coarser simplex-host bound $n/(n-1)$ and the sharp planar value. Klain's inscribed-polytope theorem implies the finite-direction criterion; we give explicit envelopes and translations and optimize their volume. See [the dated search record](priority.md) for the closest work and limits of the priority assessment.

## Verification and files

The Lean formalization verifies Theorem 1 (sharp ratio, attainment, and uniqueness up to translation for every full-dimensional simplex host), the edge-direction reduction, the exact $597/512$ volume ratio of the three-dimensional rational witness, and the strict refutation of $(36+28\sqrt{14})/121$. Independently, `scripts/check.py` checks the exact rational three-dimensional polytope volume and shadow containment of the $597/512$ witness together with a negative control.

[Paper](paper.pdf) · [TeX](paper.tex) · [Lean](lean/) · [Exact checker](scripts/check.py) · [Verification](verification.md)

