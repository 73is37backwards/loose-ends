# Verification

References to this result's paper (its sections, lemmas and theorem numbers) are to the archived version: [paper.pdf](https://github.com/73is37backwards/loose-ends/blob/fe60fc6a7b565488b662e4ff084632d71a43ce5a/problems/nathanson_binary_dense_comparison/paper.pdf).

## Source and exact scope

M. B. Nathanson, *Problems in additive number theory, I*, [arXiv:math/0604340v2](https://arxiv.org/abs/math/0604340v2), Problem 7, preprint p. 5 (2006); published in *Additive Combinatorics*, CRM Proc. Lecture Notes 43 (2007), 263–270, [author's copy](https://www.theoryofnumbers.com/melnathanson/pdfs/nath2007-118.pdf), p. 267. The original asks for prevalence of a strict comparison between distinct normalized integer binary forms, using the words “most or for almost all.” The normalization is $u\ge|v|\ge1$, $\gcd(u,|v|)=1$, and the image permits equal choices of the two variables.

The theorem completely classifies almost-all strict comparisons when $A$ is uniformly sampled among all subsets of $`\{0,\ldots,N\}`$. This is a specified model, not a measure-independent assertion. Nathanson himself discusses different measures in [arXiv:0807.2073v1](https://arxiv.org/abs/0807.2073v1), Section 4, Problem 8. The result does not decide the exact majority threshold $1/2$ or precise limiting proportions for equal coefficient weights.

## Prior work and priority screen

- Nathanson, O'Bryant, Orosz, Ruzsa and Silva, *Binary linear forms over finite sets of integers*, Acta Arithmetica 129 (2007), 341–361, [DOI](https://doi.org/10.4064/aa129-4-5), gave finite witnesses in both directions. The modular full-image/omitted-residue technique is already present in their Theorems 8–9; the new ingredient here is the reflected endpoint pattern and its positive probability under uniform sampling.
- Martin and O'Bryant, *Many sets have more sums than differences*, CRM Proc. Lecture Notes 43 (2007), 287–305, [DOI](https://doi.org/10.1090/crmp/043/16), established positive proportions for the classical sum/difference pair and developed the endpoint-fringe approach. The arithmetic result here concerns arbitrary normalized two-variable forms, including the classical case as a known special case.
- Iyer, Lazarev, Miller and Zhang, *Generalized more sums than differences sets*, J. Number Theory 132 (2012), 1054–1073, [DOI](https://doi.org/10.1016/j.jnt.2011.10.006), concern iterated signed sumsets rather than general two-variable dilates.
- Hegarty and Miller, *When almost all sets are difference dominated*, Random Structures Algorithms 35 (2009), 118–136, [DOI](https://doi.org/10.1002/rsa.20268), Theorem 3.1 with (1.3), uses a vanishing inclusion probability. Jeong and Miller, [arXiv:2309.01801v3](https://arxiv.org/abs/2309.01801v3), Theorem 1.1 and (1.6), likewise treat sparse random images, not fixed-probability sampling. Nevertheless, they imply the unequal-weight comparison here: couple a subset with inclusion probability $N^{-1/4}$ inside the uniformly sampled set using common independent uniforms. The sparser set already fills all but $o(N)$ of the larger form’s span with probability tending to one, whereas the smaller span bounds the competing form deterministically. This does not decide the equal-weight case.

Searches on 22 December 2026 used exact source/problem references, binary linear forms, uniform random subsets, weighted sumsets, dilates, fringe patterns, and positive lower proportion terminology; related primary results and the repository were examined. Repeat indexed searches of Is It Solved, ProofXiv, TrureTuring, Left to Solve and Palomar found no matching resolution. All-state GitHub PR search for the exact Nathanson/binary-form/almost-all terms returned no matches; broader results were unrelated. Fork-inclusive repository searches for the exact title and theorem terms returned no repositories. These indexed searches do not guarantee full registry coverage. No matching general fixed-probability equal-weight classification was located. This is a bounded priority screen, not proof of absolute priority. The repository's earlier directed finite comparison theorem concerns arbitrary same-arity linear forms, not this distributional comparison.

## Proof and formal scope

Independent reviewers reconstructed the proof from the primary question, including signed normalization, both orders of the residue patterns, zero and repeated-entry exceptions, injective neighborhood choices, independent disjoint blocks, bounded representation intervals, integer fringe transfer, uniform tails, conditioning on exact endpoint bits, all quantifiers and strict cardinality comparisons. The final paper's changes to the earlier modular attribution and direct middle-full tail proof were reviewed again. The exact theorem is not a statement about majority frequency.

The twelve new modules are:

- `ModularCore.lean`, `PrimeChoice.lean`, `ResidueWitness.lean`: consistent bit prescriptions and matching in finite fields, suitable primes, all equal-weight residue comparison cases including opposite signs.
- `Interval.lean`, `Matching.lean`, `FringeTransfer.lean`: ordered bounded representations, disjoint pairs, deterministic modular-to-integer fringe lifting and the bridge from normalized to literal signed integer image cardinalities.
- `FringeProbability.lean`, `Coupling.lean`, `TailBounds.lean`, `TailAsymptotic.lean`, `DenseProbability.lean`: exact independent finite-bit events, conditioning, geometric middle-tail bounds and uniform eventual estimates. The finite probability development already in `problems/nathanson_linear_forms_comparison/lean/Probability.lean` is imported, not duplicated.
- `Main.lean`: uniform bit-set bijection and the three headline statements `DenseBinary.nathanson_problem7_almost_all`, `DenseBinary.smaller_span_literal_zero`, and `DenseBinary.equal_span_literal_both`.

All twelve exact repository-qualified public modules compiled with Lean 4.36 and Mathlib v4.36.0 using `-DwarningAsError=true`, exit 0. The three headline declarations were checked after importing the actual final qualified `Main.lean`; each depends exactly on `propext`, `Classical.choice`, and `Quot.sound`.

The probability space consists of all bit functions on `Fin (N+1)` with equal weights, and the bijection with all subsets of the interval is formalized. The precise headline types use literal signed integer image cardinalities; no external probabilistic theorem or unproved residue witness is assumed. The mathematical paper and Lean both use central interval coverage to prove the unequal-weight comparison.

## Reproduction and diagnostic tests

After the repository build and axiom audit, run:

~~~sh
python3 problems/nathanson_binary_dense_comparison/scripts/check.py
~~~

Independent standard-library diagnostics use exact residue-compressed integer bitsets. They verified 48 lifted strict comparisons (40 unequal absolute-pair/sign arrangements and eight opposite-sign cases), 5,100 literal signed-to-normalized comparisons, and a negative control for the zero loop. The largest lifted fringe and interval tested were $K=112281$, $N=224739$. A seeded finite search finds residue witnesses, which are subsequently checked by exact enumeration; these checks are not a proof of any universal or asymptotic assertion. All passed.
