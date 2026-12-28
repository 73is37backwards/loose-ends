# Páles' problem on the stability of monotone maps

**Source:** Zs. Páles, *Remark (Open problem on the stability of monotonicity)*, in: Report of Meeting, The Nineteenth Katowice–Debrecen Winter Seminar, [Ann. Math. Sil. 33 (2019)](https://doi.org/10.2478/amsil-2019-0002), pp. 319–321. Also Páles, [General Inequalities 8, Problem 3.1](https://ftp.gwdg.de/pub/misc/EMIS/journals/JIPAM/images/GI8/Art49_v4n3_GI8.pdf), posed in 2002, published 2003, pp. 15–16.

**Status:** Solved. Both stability questions have negative answers in every dimension $n\ge2$; the question of 2019 had been answered some hours earlier by Kravatskiy.

## Statement and result

Let $D\subseteq\mathbb R^n$ be open and convex. A map $p:D\to\mathbb R^n$ is $\varepsilon$-nondecreasing if $\langle p(x)-p(y),x-y\rangle\ge-\varepsilon\lVert x-y\rVert$ for all $x,y\in D$, and monotone if this holds with $\varepsilon=0$. Páles asked whether there is a constant $c_n$ such that every $\varepsilon$-nondecreasing map is within uniform distance $c_n\varepsilon$ of a monotone map. For $n=1$ this is true with $c_1=1/2$.

We prove, for every real inner product space of dimension at least two:

- Maps. On every nonempty open $D$ and for every $\varepsilon>0$ there is an $\varepsilon$-nondecreasing map that is not at finite uniform distance from any monotone map. So no constant $c_n$ exists for $n\ge2$, whatever $D$ is.
- Functions. On every nonempty open convex $D$ there is a function with $f(tx+(1-t)y)\le tf(x)+(1-t)f(y)+\varepsilon t(1-t)\lVert x-y\rVert$ that is not the sum of a convex and a Lipschitz function. On the whole space there is one that is not the sum of a convex, a Lipschitz and a bounded function. This also refutes the 2002 problem on approximate convexity: set its additive error to zero and its distance-dependent error coefficient to $\varepsilon$.

## Prior work

- Páles ([Proc. Amer. Math. Soc. 131 (2003)](https://doi.org/10.1090/S0002-9939-02-06552-8)) proved the positive answer for $n=1$ and the corresponding decomposition for approximately convex functions of one variable.
- The class of functions above was introduced by Jofré, Luc and Théra ([Nonlinear Anal. 33 (1998)](https://doi.org/10.1016/S0362-546X%2897%2900511-7)). The 2002 problem was posed explicitly in the conference report.
- [Kravatskiy (23 December 2026)](https://github.com/alexlegeartis/MathNotSlop/blob/5158d4a5d056880166d98dedffc5a9e5d8872b00/results/analysis/pales-stability-monotonicity/note.tex) answered the question of 2019 some hours before this page, with maps on a strip, one of them at infinite distance from every monotone map. The contributions here are the same failure on every nonempty open set, the construction with functions, and the negative answer to the 2002 problem.

## Verification and files

Lean proves the statements in the two bullets above, with no external premise.

- [Archived paper](https://github.com/73is37backwards/loose-ends/blob/fe60fc6a7b565488b662e4ff084632d71a43ce5a/problems/pales_monotone_stability/paper.pdf)
- [Lean development](lean/Main.lean) · [Archived verification](https://github.com/73is37backwards/loose-ends/blob/9076ae0c418c068df6aed7a87d6968b6651fdea8/problems/pales_monotone_stability/verification.md) · [Numerical checks](scripts/check.py)
