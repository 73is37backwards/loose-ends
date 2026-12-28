# Szostok's conjecture on linear functional inequalities

**Source:** T. Szostok, *Remark (Open problem on linear functional inequalities)*, in: Report of Meeting, The Twentieth Debrecen–Katowice Winter Seminar, [Ann. Math. Sil. 34 (2020)](https://doi.org/10.2478/amsil-2020-0007), pp. 301–302.

**Status:** Disproved for every odd $k$. For even $k$ the hypothesis is never satisfied.

## Statement and result

Consider the inequality

$$\sum_i a_i f(\alpha_i x+(1-\alpha_i)y)\ge 0\qquad(x,y\in\mathbb R)$$

with rational $\alpha_i\in[0,1]$. Szostok conjectured: if a continuous $f:\mathbb R\to\mathbb R$ satisfies it exactly when $f$ is $k$-convex, then every solution $f:\mathbb R\to\mathbb R$, continuous or not, satisfies $\Delta_h^{k+1}f\ge0$.

- Odd $k$: false. For each odd $k$ there is an explicit inequality with $2k+4$ terms whose continuous solutions are exactly the continuous $k$-convex functions, and which has a solution with $\Delta_h^{k+1}f(x)<0$ for some $x$ and $h$.
- The case $k=1$. The inequality is $2f(\frac{3x+2y}5)+2f(\frac{2x+3y}5)\le f(x)+f(\frac{4x+y}5)+f(\frac{x+4y}5)+f(y)$. Its continuous solutions are the convex functions, but it has a solution that is not Jensen convex.
- Even $k$: vacuous. No inequality of this form has exactly the $k$-convex functions as its continuous solutions.

The irregular solutions are unbounded on every interval and are not explicit on $\mathbb R$: they use a $\mathbb Q$-linear projection $\mathbb R\to\mathbb Q$. We do not determine which inequalities have only regular solutions, or which weaker regularity condition is enough.

## Prior work

- Bessenyei and Páles ([Proc. Roy. Soc. Edinburgh Sect. A 140 (2010)](https://doi.org/10.1017/S0308210509001188)) treated the continuous solutions of such inequalities, under conditions on their moments.
- For irrational weights the conclusion was known to fail, since $t$-Wright convexity does not imply Jensen convexity in general. The source excludes this case. Our [public proof](https://github.com/73is37backwards/loose-ends/pull/81) was posted on 23 December 2026. A [note by Kravatskiy](https://github.com/alexlegeartis/MathNotSlop/blob/57c0f93793a5b029ea0adff8e445756807186787/results/analysis/szostok-rational-inequality-counterexample/note.tex) posted on 24 December also refutes every odd order; its final paragraph gives the even-order obstruction under the same two-sided convention. These dates compare the two public proofs, not all possible antecedents.

## Verification and files

Lean proves the three bullets above, with no external premise. There, $k$-convexity of a continuous function means $\Delta_h^{k+1}f\ge0$ for $h\ge0$, and for $k=1$ it is shown to agree with Mathlib's `ConvexOn`.

- [Archived paper](https://github.com/73is37backwards/loose-ends/blob/fe60fc6a7b565488b662e4ff084632d71a43ce5a/problems/szostok_linear_inequalities/paper.pdf)
- [Lean development](lean/Main.lean) · [Archived verification](https://github.com/73is37backwards/loose-ends/blob/9076ae0c418c068df6aed7a87d6968b6651fdea8/problems/szostok_linear_inequalities/verification.md) · [Numerical checks](scripts/check.py)
