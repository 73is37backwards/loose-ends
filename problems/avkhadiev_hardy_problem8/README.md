# Avkhadiev: weighted Hardy inequality, Problem 8

**Source:** F. G. Avkhadiev, [Hardy–Rellich Type Inequalities with Sharp Constants](https://shelly.kpfu.ru/e-ksu/docs/F_527803482/K_2_Avkhasiev.pdf#page=308), equation (7.13), Problem 8, p. 308 (2026); see also his [2021 survey](https://doi.org/10.1007/s13324-021-00568-3).\
**Status:** Refuted in dimension three for $p\ge 2^{640}$; proved for all exponents in dimensions at least four. Both conclusions are checked in Lean without extra axioms.

## Statement and result

For a nonempty proper open set $\Omega\subset\mathbb R^n$, write $d(x)$ for the distance to its boundary and, for $p\ge1$, let

$$c_p(2,\Omega)=\inf_{0\ne u\in C_c^1(\Omega)}
\frac{\int_\Omega d^{p-2}|∇ u|^p\,dx}{\int_\Omega d^{-2}|u|^p\,dx}.$$

The proposed upper bound is $((n-2)/p)^p$ for all $n\ge3$ and $p\ge1$. We prove it for every $n\ge4$ and $p\ge1$ (sharp by the classical punctured-space example). In $\mathbb R^3$ there exists a single nonempty proper path-connected open set with

$$c_p(2,\Omega)\ge\left(\frac{1}{p(1-2^{-24})}\right)^p>p^{-p}
\qquad\text{for every real }p\ge2^{640}.$$

This refutes the universal assertion. The interval $2<p<2^{640}$ in dimension three is not settled here.

## Prior work

[Yessirkegenov (2026), Corollary 6.6 and Remark 6.7](https://arxiv.org/abs/2612.37951v1), proved the bound for $1\le p\le(n+1)/2$ in $n\ge3$. The present positive proof is based on an explicit distance profile. The counterexample uses a rational finite system of similarities, a strict quasihyperbolic shortcut and a branching estimate. Variable-radius averaging has earlier precedents in Yessirkegenov's Section 7 and [Chu–Miller–Walkington–Wang](https://arxiv.org/abs/2004.09589v3). Targeted literature, arXiv, research catalogues and public formalization searches found no equivalent earlier result; this is not a guarantee of priority.

## Verification and files

[Lean](lean/main.lean) checks both headline theorems with the actual frontier distance, Euclidean gradient and compactly supported $C^1$ tests, and checks the concrete counterexample's connectedness and quantitative lower bound. The classical punctured-space sharpness example is not part of the formal result. The pinned Lean build and [all-declaration audit](scripts/audit.lean) check 83 modules and 2,105 local declarations with no extra axioms or unsafe declarations. To reproduce, run `lake build problems.avkhadiev_hardy_problem8.lean.main` and `lake env lean problems/avkhadiev_hardy_problem8/scripts/audit.lean` from the repository root.
