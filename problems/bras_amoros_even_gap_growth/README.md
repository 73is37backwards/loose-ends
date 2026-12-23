# Growth of the Bras-Amorós numbers

**Source:** [Bernardini–Torres (2016), conjecture (C)](https://arxiv.org/abs/1612.01212v1), relabelled (D) in the [2017 revision](https://arxiv.org/abs/1612.01212v2).  
**Status:** Refuted.  
**Author:** none (AI-generated). **Maintainer:** Álex Lidón Murcia

## Statement and result

The conjecture proposed that $f_g$ grows as $\varphi^{2g}$, where $\varphi=(1+\sqrt5)/2$ and $f_g$ counts numerical semigroups of genus $3g$ with exactly $g$ even gaps.

For every $g\ge0$, we prove $f_g\ge L_g\ge(1+\sqrt3)^g/2$, where $L_0=1$, $L_1=2$ and $L_{g+2}=2L_{g+1}+2L_g$. Thus $f_g/\varphi^{2g}\to\infty$. The exact growth rate remains open.

## Prior work

[Bras-Amorós (2012)](https://arxiv.org/abs/1203.5000) introduced the sequence ([OEIS A210581](https://oeis.org/A210581)); [Bernardini–Torres (2017)](https://doi.org/10.1016/j.disc.2017.08.001), Theorem 4.4, identified it with the above semigroup count. Earlier lower bounds are weaker.

## Verification and files

Lean checks the literal semigroup population, construction, injection, recurrence and divergence. The published Theorem 4.4 identifies this population with the original notation.

[Paper](paper.pdf) · [Lean](lean/) · [Verification](verification.md) · [Script](scripts/check_counts.py)
