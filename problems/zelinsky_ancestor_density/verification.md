# Verification and source review — Zelinsky Conjecture 35

## Scope and priority
- Original J. Zelinsky, Journal of Integer Sequences 5 (2002), Article 02.2.8, pp. 9–10. Generator and recursive ancestor definitions on p. 9; Conjecture 35 on p. 10 concerns every fixed ancestor k. The author describes the even case as straightforward and leaves it to the reader; our fixed-even-ancestor proof is supplied for completeness. The new contribution is the odd-ancestor argument, uniformly over all odd ancestors.
- Generator divisibility criterion is the necessary direction of Abel–Lauer–Redi (2021), Theorem 4, proof. It is not claimed new.
- Targeted literature and formal-conjectures searches (including Formal Conjectures, ProofXiv, Left to Solve and Palomar) did not locate an earlier proof of the odd-ancestor case. This is not a proof of absolute priority.

## External estimates
- Hardy–Ramanujan, 1917, Lemma A, equation (2.21): their pi_(nu+1)(Y) counts squarefree positive integers with nu+1 prime factors, with constants uniform over all nu≥0 and Y≥2. The Lean Qset has exactly this count, via integer floor. Increasing the positive constants if necessary gives the nonstrict inequality in the predicate HR.
- Claudia Spiro, 1985, Theorem 1, p. 81: T(x)=x/sqrt(log x)*(log log x)^(-1+o(1)), with T counting n≤x and τ(n)∣n. It is also explicitly recalled by C. Spiro-Silverman, 1994, p. 307, Theorem (i). The Lean predicate SpiroLower is only its eventual lower consequence for every ε>0; it introduces no additional claim about descendant counts.

## Mathematical checks
- Nonempty transitive generation chains use arbitrary finite positive exponent lists, with distinct absent primes; all intermediate roots and generated values are tau numbers. Existing prime exponents are preserved.
- Odd ancestor obstruction: immediately before prime 2 enters, the predecessor m is an odd tau number, hence an odd square, with e+1 dividing m. Thus e+1 divides v² in the terminal decomposition n=2^e v²u. This is the unique extra condition used for arbitrary odd ancestors.
- Exceptional counts, Hardy–Ramanujan bounds per fixed (e,v), geometric/Poisson exponential moments, squarefree-kernel central interval spacing, and final limits checked independently. The finite weighted sum bound is O(t^(-18)) on the scale λ∼t^16, leading to O(L^(-9/8)) in the human odd-ancestor bound.
- The full new proof was compiled once before a cloud reset: theorem conjecture35_HR_Spiro reported only standard axioms (propext, Classical.choice, Quot.sound). Independently audited mathematically by two agents (PASS); independent compilation was interrupted by the reset. A subsequent recovery rebuilt source from the exact history, reconstructing the generator module with equivalent statements. A subsequent complete clean build of all 26 original/recovered modules finished with exit code zero; the fixed-ancestor theorem and the later two uniform odd-ancestor assertions each reported only the standard axioms. The final repository-qualified build compiled all 25 new modules (including main) with warnings treated as errors under Lean 4.36 and the repository Mathlib pin. The three headline declarations `conjecture35_HR_Spiro`, `odd_ancestor_density_HR_Spiro` and `odd_ancestor_bound_HR` each report exactly the standard axioms `propext`, `Classical.choice`, `Quot.sound`. Three harmless linter warnings in the initial qualified build were corrected and the full new module set rebuilt. Repository-wide build and axiom audit passed on main commit [679ba29](https://github.com/73is37backwards/loose-ends/commit/679ba294a4f650b8e1d6599c70c024109874dbdb), [CI run 51320644930](https://github.com/73is37backwards/loose-ends/actions/runs/51320644930): 455/455 requested declarations used only standard axioms.


## Lean declaration crosswalk
| Mathematical assertion | Declaration |
|---|---|
| Original generation and nonempty ancestor chain | ZelinskyPrimitive.Generator; ZelinskyAncestor.Direct, Ancestor |
| Original divisor-counting predicate and counting function | ZelinskyPrimitive.Tau, tauFinset |
| Necessary generator criterion | ZelinskyAncestor.generator_divides |
| Uniform squarefree-kernel obstruction for odd ancestors | ZelinskyAncestor.odd_ancestor_even_exponent_divides_square, tau_decomposition |
| HR and Spiro inputs | ZelinskyAncestor.HR, SpiroLower |
| Weighted central and tail estimate | ZelinskyAncestor.weighted_total_scale |
| Exact finite upper bound for all odd ancestors | ZelinskyAncestor.odd_bound_explicit |
| Fixed even-ancestor upper bound | ZelinskyAncestor.even_eventual |
| Exact integer limit of the original Conjecture 35 | ZelinskyAncestor.conjecture35_HR_Spiro |
| Uniform odd-ancestor limit | ZelinskyAncestor.odd_ancestor_density_HR_Spiro |
| Uniform odd-ancestor O(X/(sqrt(log X) L^(9/8))) estimate (HR only) | ZelinskyAncestor.odd_ancestor_bound_HR |

The original positive-integer quantifier is contained in the Lean theorem's natural-number quantifier. Integer bounds suffice for real-parameter limits because all counts are constant between consecutive integers. The definition of Ancestor uses a nonempty transitive closure, as required by the original recursive definition. The stronger finite bound is given on the scale t, which is comparable to (log log X)^(1/16).

Boundary examples: the original chain 9→36→180 has the terminal decomposition e=2, v=3, u=5; the obstruction is 3∣9. The tau number 8 has e=3, v=1, u=1, so 4∤1; it has no odd ancestor. No enumerative evidence is used as a premise of the theorem.

Repeated priority screen against final odd-ancestor result: searches for exact Conjecture 35, `tau numbers` + `odd ancestor` + density, and Zelinsky/Spiro ancestor conjecture returned the original 2002 paper or mirrors, not a prior resolution. The 2021 primary ALR publisher PDF p. 115 verifies both directions of the generator condition used for the example; original Zelinsky Theorem 2 gives the odd-tau-square fact.

## Computational and editorial checks

`python3 scripts/check_ancestors.py` exhaustively checked the 1,226 tau numbers and 1,502 direct generation edges up to 20,000, including 13 odd and 172 even descendants of odd ancestors. All odd-square and even-descendant divisibility checks passed; the chain 9→36→180 and the rejected example 8 passed. This finite check is supplementary, not a proof of the limit. The final exact TeX was compiled with Tectonic, references resolved, all four pages visually inspected with no overfull or underfull boxes or unresolved citations.
