# Nguyen–Stancu: concavity of Ornstein–Uhlenbeck torsion

**Source:** [Nguyen and Stancu (2026), arXiv:2610.31405v1](https://arxiv.org/abs/2610.31405v1), §1, p. 2, the two questions below Theorem 1.1.\
**Status:** Refuted, both questions.

## Statement and result

For a bounded open convex domain $\Omega\subset\mathbb R^n$, let $u$ solve $-\Delta u+x\cdot Du=1$ (where $Du$ is the gradient of $u$) with zero boundary values. Is $\sqrt u$ or $\log u$ always concave?

Neither is. A planar trapezoid with $h=2^{-20}$, given by $|x|<2$ and $|y+1|<h(1+hx)$, refutes square-root concavity by polynomial comparison barriers. For every integer $D\ge10^{22}$, the centrally symmetric convex domain $|x|+\lVert y\rVert<\frac{999}{1000}\sqrt D$ in $\mathbb R\times\mathbb R^D$ refutes log-concavity and every positive power concavity simultaneously. At the axial points $0,\sqrt D/10,\sqrt D/5$, the torsion values satisfy $u_m^2<u_lu_r$ (middle, left, and right values) by concentration of the OU process and a uniform bound on its expected exit time. Not settled here: $\log u$ for $2\le n\le10^{22}$ and $\sqrt u$ for $3\le n\le10^{22}$.

## Prior work

For the ordinary Laplacian, square-root concavity was proved by [Makar-Limanov (1971)](https://www.mathnet.ru/php/archive.phtml?jrnid=mzm&option_lang=eng&paperid=9647&wshow=paper) and [Kennington (1985)](https://iumj.org/article/3195/). Nguyen–Stancu prove nonconcavity of $u$ itself and concavity on centered ellipses; their [companion paper](https://arxiv.org/abs/2608.29941) concerns integrated Gaussian torsional rigidity instead. No earlier counterexample to either question was found.

## Verification and files

[Lean](lean/main.lean) checks both constructions and the actual concavity failures, with explicit classical premises: planar Dirichlet existence, regularity, positivity and comparison ([Gilbarg–Trudinger](https://doi.org/10.1007/978-3-642-61798-0), §§3, 6), and for the high-dimensional result, the OU Gaussian coordinate laws, Doob maximal inequality, measurable exit times, killed Markov property, rotational invariance and the Dirichlet expected-exit representation (Dynkin's formula; Øksendal, 5th ed., Thm. 7.4.1). All new moment, concentration, tail, barrier and midpoint estimates are derived in Lean.
