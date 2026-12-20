# Transitive saturation below the ordered Ramsey bound

**Status:** Problem 24 answered negatively; checked in Lean 4.

[Damásdi, Dong, Scheucher, and Zeng, *Saturation results around the Erdős–Szekeres problem*](https://doi.org/10.1016/j.ejc.2025.104236), Problem 24, asks whether the transitive saturation number for ordered monotone paths in triple systems equals the maximum avoiding order.

Every triple of an ordered vertex set has a colour. Transitivity requires that if `abc` and `bcd` have the same colour for `a<b<c<d`, then so do `abd` and `acd`. A path on $k$ vertices uses the $k-2$ successive triples of its increasing vertex list. Here $k,\ell$ count vertices, not edges. We forbid a red path on $k$ vertices and a blue one on $\ell$ vertices. A transitive, avoiding colouring is saturated if no proper transitive, avoiding extension preserves both order and old colours.

## Result

There exists a saturated colouring on **19** vertices for $(k,\ell)=(5,5)$, where the maximum avoiding order is **20**. For every $k,\ell\ge5$, there is a saturated colouring of order

$$\binom{k+\ell-4}{k-2}-\binom{k+\ell-10}{k-5}.$$

This is an upper bound on the saturation number and a strict separation from the maximum avoiding order. It is not a formula for the minimum. No planar realization is asserted.

## Proof sketch

1. The witness is an explicit 969-bit colouring. The quartets and five-vertex paths pass the finite transitivity and avoidance checks.
2. In each of the 20 insertion positions, the colours already fixed force more colours until a forbidden pattern appears. [The certificate](certificate.txt) records every local step. Lean also verifies that arbitrary proper extensions reduce to one insertion.
3. Put a saturated $(k-1,\ell)$ block before a saturated $(k,\ell-1)$ block. Colour mixed triples red when both of their first two vertices are in the left block and blue when both of their last two vertices are in the right block. An attempted extension then forces two boundary paths that one interface triple must extend in one of the two colours. Pascal's identity propagates the strict deficit.

## Lean

The main theorem, `TransitiveSaturation.maximalFamily`, constructs a transitive avoiding colouring of the stated size for all $k,\ell\ge5$; every proper transitive extension contains a forbidden path. It also proves the strict comparison with the classical binomial bound. It uses only `propext`, `Classical.choice`, and `Quot.sound`.

| File | Contents |
|---|---|
| [seed.lean](lean/seed.lean) | Ordered colourings, transitivity, five-vertex paths, and insertion |
| [witness.lean](lean/witness.lean) | Explicit seed colouring and finite verification for all gaps |
| [proper.lean](lean/proper.lean) | Restriction from a proper copy to one new vertex |
| [main.lean](lean/main.lean) | Saturation under concatenation, boundary colourings, and the general strict bound |

Reproduce with `lake build problems.ddzs_transitive_saturation.lean.main`.

## Scripts

| File | Check |
|---|---|
| [verify.py](scripts/verify.py) | Independently checks the seed and all 20 gaps by propagation; rejects a one-bit mutation |
| [check_encoding.py](scripts/check_encoding.py) | Compares the 969 colours printed in the paper with the Lean definition |

## Prior and independent work

[Damásdi–Dong–Scheucher–Zeng, arXiv:2312.01223v3](https://arxiv.org/abs/2312.01223v3) proves equality without requiring transitivity (Theorem 5) and asks about the transitive setting (Problem 24). The geometric combination in their Lemma 13 is a precursor to the abstract concatenation here. The underlying maximum avoiding order is classical, see [Moshkovitz–Shapira](https://doi.org/10.1016/j.aim.2014.06.008). Targeted searches for the problem number, full title, and keywords did not locate an earlier strict-separation result in this transitive setting.

[Paper (PDF)](paper.pdf) · [LaTeX source](paper.tex)

