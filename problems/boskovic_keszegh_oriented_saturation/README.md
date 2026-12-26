# Bošković–Keszegh Question 4.1: a universal upper bound for oriented saturation

**Source:** [Bošković–Keszegh, Question 4.1](https://arxiv.org/html/2610.18600v1#S4).  
**Status:** Proved; checked in Lean.

## Statement and result

For each fixed oriented pattern $F$ with at least one arc, a saturated host with $n$ vertices can omit a positive constant times $n^2$ of the possible pairs. The constant may depend on $F$. The result also gives a saving of $n\lfloor\sqrt n\rfloor$ with an $F$-dependent threshold. It does not give the exact saturation number.

## Prior work

[Jacobson–Tennenhouse](https://combinatorialpress.com/jcmcc-articles/volume-080/oriented-graph-saturation/) had shown a strict saving; the new bound quantifies it for every fixed pattern in scope.

## Verification and files

[Archived paper](https://github.com/73is37backwards/loose-ends/blob/fe60fc6a7b565488b662e4ff084632d71a43ce5a/problems/boskovic_keszegh_oriented_saturation/paper.pdf) · [Lean](lean/)
