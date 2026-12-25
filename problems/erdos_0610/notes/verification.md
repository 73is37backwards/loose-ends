# Verification record

## Exact statement and proof

The manuscript proves a lower bound for the maximum size of a vertex set containing no inclusion-maximal clique of size at least two. Its complement intersects every such clique, and conversely every transversal has a safe complement. The Lean definition `CliqueTransversal` uses that literal convention on any finite simple graph. No nontriviality or connectedness hypothesis is imposed. The first #610 assertion is proved with the original strict eventual real quantifier; the stronger order is not claimed.

| Paper claim | Lean declaration |
| :--- | :--- |
| Local weighted partition estimate | `Clique610.local_weight_bound` |
| Finite global estimate | `Clique610.maxSafeCard_parameter_nat` |
| Near-sharp bound for maximum safe set | `Clique610.erdos610_sqrt_log_bound` |
| Near-sharp bound for actual transversal | `Clique610.erdos610_transversal_sqrt_log_bound` |
| Exact literal threshold $n\geq 2^{65536}$ | `Clique610.erdos610_transversal_explicit` |
| First assertion, uniform eventual strict inequality | `Clique610.erdos610_first_question` |

The local module formalizes the hereditary families, maximal clique profiles, weighted subset sums and the two occupancy cases. The global module identifies the exact exterior fibers, then sums conditional bounds and double counts edges. The arithmetic module supplies the explicit constants and uniform divergence independently of any external graph theorem.

## Pinned toolchain and reproducibility

Lean 4.36.0, mathlib revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The final repository-layout build and a fresh dependency-closed compilation of all 13 modules succeeded with warnings treated as errors for the cold check. An independent complete axiom scan of all 244 declarations owned by those modules found only `propext`, `Classical.choice`, and `Quot.sound`. All headline declarations were checked; no extra mathematical assumptions or axioms, `sorry`, `admit`, or `native_decide` is used. Remote CI is a separate gate on the exact PR head.

From the repository root:

```sh
lake build problems.erdos_0610.lean.main
lake env python3 problems/erdos_0610/scripts/check.py
lake env lean problems/erdos_0610/scripts/audit.lean
python3 problems/erdos_0610/scripts/verify_finite_fibers.py
```

The exhaustive finite checker uses exact rational arithmetic and has three mutation-detecting negative controls. See [finite checks](finite-checks.md) for exact counts and scope.

## Independent review and manuscript

Two independent mathematical reviewers reconstructed the proof, checked the exact original question and the distinction from the stronger earlier claim, investigated the reported reconstruction gap, verified all constants and checked the Lean theorem interfaces. The final five-page manuscript was built twice and all pages were visually inspected independently, without clipping, missing expressions, or unresolved references. TeX SHA-256 `13717e322be59a220952c531cc7a9f6d781b796fa3b40d142a81d7feeb804b0b`; PDF SHA-256 `7f3faf2adf9c94778d2668e8e0de8057408cf7bfadaa2cc2d5c15399c9d06a74`. These checks are independent AI review, not a human referee report.
