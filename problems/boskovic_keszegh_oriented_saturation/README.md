# Bošković–Keszegh Question 4.1: a universal upper bound for oriented saturation

**Source:** [Bošković–Keszegh, Question 4.1](https://arxiv.org/html/2610.18600v1#S4).  
**Status:** Proved; checked in Lean.

## Statement and result

For each fixed oriented pattern $F$ with at least one arc, there is a constant $c>0$ such that, for all large $n$, some saturated graph on $n$ vertices omits at least $cn^2$ of the possible pairs. The constant depends on $F$. The result also gives a saving of $n\lfloor\sqrt n\rfloor$ once $n$ exceeds a threshold that depends on $F$. It does not give the exact saturation number.

## Prior work

[Jacobson–Tennenhouse](https://combinatorialpress.com/jcmcc-articles/volume-080/oriented-graph-saturation/) had shown a strict saving. After Question 4.1, Bošković and Keszegh suggest a linear saving for patterns where their construction applies. The quadratic saving here holds for every fixed pattern with an arc; its coefficient need not be uniform in the pattern.

## Verification and files

[Archived paper](https://github.com/73is37backwards/loose-ends/blob/fe60fc6a7b565488b662e4ff084632d71a43ce5a/problems/boskovic_keszegh_oriented_saturation/paper.pdf) · [Lean](lean/)
