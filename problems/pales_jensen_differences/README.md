# Páles' problem on differences of Jensen convex functions

**Source:** Zs. Páles, *Problem 2*, in: Report of Meeting, The Thirteenth Katowice–Debrecen Winter Seminar, [Ann. Math. Sil. 27 (2013)](https://journals.us.edu.pl/index.php/AMSIL/article/view/14008), pp. 120–121.

**Status:** Solved. The answer is negative on every nonempty open interval, even for bounded functions.

## Statement and result

The classical second-variation characterization states that a function on an open interval is a difference of two convex functions if and only if its second-order variation is finite on every compact subinterval $[a,b]$. For a difference of two Jensen convex functions, the variation over partitions with $(t_i-a)/(b-a)\in\mathbb Q$ is finite. Páles asked for a proof of the converse.

The converse is false. There is a function $f:\mathbb R\to[-\frac12,\frac12]$ such that

- for all $a,d$ the function $r\mapsto f(a+rd)$, $r\in\mathbb Q$, extends to a real analytic function on $\mathbb R$, so the second-order rational variation of $f$ is finite on every $[a,b]$;
- on no nonempty open interval is $f$ a difference of two Jensen convex functions.

For continuous $f$ the converse follows from the classical theorem of Riesz; this is not a new claim.

## Prior work

- Riesz ([Ann. Sci. École Norm. Sup. 28 (1911)](https://doi.org/10.24033/asens.633)) proved the equivalent bounded-variation derivative criterion (Section II, pp. 34–36); the Jordan decomposition gives the convex difference. The introduction of second variation by de la Vallée Poussin in 1908 is documented in [Leiva et al. (2019)](https://doi.org/10.2478/tmmp-2019-0023).
- Páles and Radácsi ([J. Math. Inequal. 12 (2018)](https://arxiv.org/abs/1607.04026)) prove a necessary condition of the same type for convexity with respect to Chebyshev systems and leave its sufficiency open. That question is not addressed here.
- That regularity on lines does not control functions of several variables is classical. The example uses the planar function $x^2y/(x^4+y^2)$ in two rational coordinates of $\mathbb R$. We found no earlier answer to the problem of Páles.

## Verification and files

Lean proves the two bullets above, with no external premise. The remark on continuous functions is not formalized.

- [Archived paper](https://github.com/73is37backwards/loose-ends/blob/fe60fc6a7b565488b662e4ff084632d71a43ce5a/problems/pales_jensen_differences/paper.pdf)
- [Lean development](lean/Main.lean) · [Archived verification](https://github.com/73is37backwards/loose-ends/blob/9076ae0c418c068df6aed7a87d6968b6651fdea8/problems/pales_jensen_differences/verification.md) · [Checks](scripts/check.py)
