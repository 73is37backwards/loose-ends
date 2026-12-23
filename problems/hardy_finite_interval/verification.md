# Verification

Record for the [release gate](../../REVIEW.md). Each gate is marked pass, not applicable or blocked.

## 1. Question and priority: pass

| Source statement | Result here |
| :--- | :--- |
| Gadjev, arXiv:2612.10593v3, Remark 4.3: for $1<p<2$, find $d(a,b)=q^p(1-A(p)/L^2+o(L^{-2}))$ with an explicit $A(p)$, $L=\ln(b/a)$ | $A(p)=2\pi^2q$ for all $p>1$, from an exact formula for $d(a,b)$; also with power weights |
| Bolmarcich (1976), conjecture on p. 87: for nonnegative kernels of degree $-1$ the norm on $L_p$ of an interval is $M-\frac{2\pi^2}{pq}(\gamma-\delta^2/M)L^{-2}+O(L^{-3})$ | Proved for $K(x,y)=x^{\theta/p-1}y^{-\theta/p}$, $y<x$, $\theta<p-1$. Not settled for other kernels, nor for the finite sums that he also considers |

The closest antecedent is Bolmarcich's paper, which was read in full. Its Theorem 1 covers the integral Hardy operator (its condition (3) is used only as an upper bound, and the author applies the theorem to Hardy's inequality) and gives the order $L^{-2}$ with a constant known only up to a factor; the exact value is stated there as a conjecture that "cannot be proven here". That his value equals ours was checked symbolically. New here are the exact formula for $d$, the proof of the value for these kernels, and the next term. The method is classical: Boyd (1969) reduces the problem for general weights to a boundary value problem. For the discrete inequality the value is attributed to Ackermans, and one of the two inequalities in the limit follows from it by a lemma of Gadjev, as the paper says.

The searches were made and repeated on 22 December 2026. They covered arXiv, Zenodo, GitHub repositories with collections of solved problems, the citations of Gadjev's and Bolmarcich's papers, and the web, including the literature on half-linear equations and truncated convolution operators. No proof of the conjecture and no exact formula for $p\ne2$ was found. The citation service refused the query for one related paper. The works of Beesack and Tomaselli were not read in the original. The subsequent audit of 23 December checked Ackermans directly: p. 78, formula (1), with reciprocal exponent and the input raised to the $p$th power, gives the stated discrete coefficient and an $O((\ln n)^{-3})$ error. Boyd's Theorem 1 (pp. 368–369) was also checked in the original. The Bolmarcich publisher link was unavailable during the subsequent audit; the original-source comparison above records the earlier review. This is not a guarantee of priority.

## 2. Mathematics: pass

A reviewer who did not develop the argument reconstructed every proof and compared the formula and both asymptotic terms with independent computations, including $\theta\ne0$, $\kappa\le0$ and $p<2$. No mathematical error was found. The reviewer asked for credit to Boyd, the exact scope of Gadjev's question, the interval for the root when $p=2$, and more careful attribution of the discrete result. All were checked against the sources and corrected. On recheck one sentence about Boyd's theorem was still inaccurate; it was replaced by the wording the reviewer proposed. The reviewer then compared the final text with Bolmarcich's paper; the remaining remarks on wording were accepted and applied.

## 3. Formal and computational evidence: pass

| Paper | Lean, namespace `HardyInterval` |
| :--- | :--- |
| $d_{p,\theta}(a,b)$, $T$, $\mu_*$ | `hardyConst`, `T`, `muCrit` |
| Theorem 1, $P_\mu$ and $T$ | `P_pos_iff`, `T_strictAntiOn`, `existsUnique_mu`, `existsUnique_hardyConst` |
| Theorem 1, constant and equality | `hardyConst_eq_inv`, `exists_extremal_iff` |
| Theorem 2, leading term of (2) | `tendsto_deficit_weighted` |
| Limit (3) | `tendsto_deficit` |

- No mathematical premise is assumed.
- Not formalized: the constant $c_p$ and the error term in (2), and the remarks. The formula (4) for $\varphi$ is used in the proof but not stated in `exists_extremal_iff`.
- The full repository build (`lake build`, 19983 jobs, pinned Lean 4.36.0 and Mathlib) completed. The six modules here also compile with warnings treated as errors. The repository audit reports only standard axioms for 413 of 413 listed theorems.
- A second reviewer compared every statement with the Lean types and found no mismatch. The reviewer asked for exact wording about finite right sides and for stronger numerical tests; both were done and rechecked, with no objection left.
- [`scripts/check.py`](scripts/check.py) (numpy and scipy; under a second) ends with `All checks passed`. It compares the exact formula with a direct maximization in 36 cases and tests both asymptotic terms. Two controls, a perturbed length and a different coefficient, are rejected. This is supporting evidence, not proof.

## 4. Manuscript and repository: pass

The PDF was built from the final source with Tectonic, without warnings or unresolved references, and all five pages were inspected. The statements in the abstract, theorems, README, results index and Lean files were compared. Links were checked. Apart from this directory, the change adds one import and seven lines to `.github/axioms.lean` and one row to `RESULTS.md`.

## 5. Release: pass

Continuous integration, including the build and the global axiom audit, passed on [the pull request](https://github.com/73is37backwards/loose-ends/pull/75) before merging.
