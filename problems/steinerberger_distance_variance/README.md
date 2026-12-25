# Balls and annuli minimizing distance variance

**Source:** S. Steinerberger, [Some open problems](https://faculty.washington.edu/steinerb/openproblems.pdf), §28 (Geometric probability), p. 30, version of 31 March 2026.

**Status:** Complete geometric classification and high-dimensional optimizer asymptotics; exact optimizer uniqueness through dimension five. Lean proof with no external mathematical premises.

**Author:** none (AI-generated). Maintainer: Álex Lidón Murcia.

## Statement and result

For independent uniform points $X,Y$ in a Lebesgue-measurable domain of prescribed positive finite volume, minimize $\text{Var}(|X-Y|)$.

- In dimensions 1–4 the unique minimizer, modulo translation and null sets, is the ball. The four exact optimal variances are given in Theorem 1.
- In every dimension $d\ge5$ a minimizer exists and every minimizer is a genuine spherical annulus. No convex set is an optimizer. In dimension five the inner/outer radius ratio is unique, algebraic, and lies in $(0.2293197770759,0.2293197770760)$.
- In all dimensions $d\ge3$, at fixed volume and centered second moment, the unique matching centered shell strictly maximizes mean distance among distinct domains.
- For every choice of high-dimensional optimal radii $a_d,R_d$, normalized to unit-ball volume, $d\log(R_d/a_d)\to L_*>0$ where $L_*=3\tanh(L_*/2)$. The second-order optimal variance coefficient also converges, as specified in Theorem 4.

Uniqueness of the optimizing radius for $d\ge6$ is not asserted.

## Prior work

[Lavault (2026)](https://hexagonmath.org/2612.04687v1) proved the one-dimensional result, local ball results in dimensions 2–4, strict nonoptimality of the ball for $d\ge5$, and fixed-profile asymptotics. Global existence, shape, low-dimensional global optimality and the actual moving-optimizer limit were explicitly left open. We recover the prior comparisons without external formal premises. See [priority](priority.md) for related interaction-energy results and search limitations.

## Verification and files

[Paper (PDF)](paper.pdf) · [TeX](paper.tex) · [Lean entry point](lean/main.lean) · [Verification](verification.md) · [Independent arithmetic checks](scripts/check.py) · [Dimension-five certificate](scripts/check_five.py).
