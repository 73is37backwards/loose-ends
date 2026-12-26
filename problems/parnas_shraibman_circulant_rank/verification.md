# Verification record

References to this result's paper (its sections, lemmas and theorem numbers) are to the archived version: [paper.pdf](https://github.com/73is37backwards/loose-ends/blob/fe60fc6a7b565488b662e4ff084632d71a43ce5a/problems/parnas_shraibman_circulant_rank/paper.pdf).

## 0. Historical selection — independent reconstruction

A single reversible off-diagonal sign change yields an infinite family with all four ranks fixed. The real-rank calculation is just the sum/difference change of basis and the identity $v^TBv=\lVert v\rVert^2$; a local common-ones invariant distinguishes the construction from the circulant matrices. This is a complete answer to a stated research question and an elementary algebraic construction.

## 1. Statement and priority

**Correction, 26 December 2026.** The search described below missed an earlier result: Pullagurla (6 December 2026) had already settled every even order from 8 on. The [problem page](README.md#prior-work) gives the reference and says what is left as new.

The original question appears in [Parnas–Shraibman, arXiv:2507.05824v2 (2025), p. 5](https://arxiv.org/pdf/2507.05824v2), and unchanged in the peer-reviewed journal version [Discrete Applied Mathematics 386 (2026), 264–278, DOI 10.1016/j.dam.2026.02.014](https://www.sciencedirect.com/science/article/pii/S0166218X26000909), Section 1.1. The published full text was checked, including the factorisation definitions and rectangle equivalences in Section 1, the equivalence convention in Section 1.2, and the original uniqueness cases in Corollaries 19 and 21. For every even $n\ge8$ this formalization gives nonuniqueness; order 2, outside the paper's main range $n\ge4$, is explicitly treated. Odd order cannot satisfy the integer-valued real rank condition. The proof does not address the separate question of maximal binary rank given real rank.

Priority search, 23 December 2026: original title, author pairs, arXiv ID, final DOI, circulant uniqueness, isolation/fooling sets, signed block matrices, real rank and binary/Boolean rank. Direct issue/PR searches across the ten high-volume stores in PRIORITY.md found no matching result; code queries returned only unrelated studies, including Parnas 2018 augmentation and prior asymptotic circulant-rank work of Friesen et al. The known circulant construction is credited to de Caen, Gregory, Henson, Lundgren and Maybee (1992) by the original authors; their complete text was unavailable, but the result is described in the original article. The related [Parnas 2026 survey](https://arxiv.org/abs/2601.13900), Sections 5.2 and 5.5, mentions the earlier existence and rank bounds without solving the uniqueness question. Direct HEAD recursive tree searches across the ten solution stores and three aggregators found only unrelated cases. TrureTuring HEAD 982f7235…: full Blueprint (52,157 paths), D5 (34,355), Library (4,707), Problems (3,224), src (15) yielded only Geraci Boolean rank and unrelated separation results. Left to Solve HEAD bebb33cd…: statements 52,428 paths, no match; proofs tree truncated after 74,170 paths. OpenAI math tree truncated, one unrelated cotype binary-rank file. Seventeen directly fetched registry pages or catalogues (including ProofXiv, aiXiv, Palomar landing page, Is It Solved, Trough, Left to Solve, Open Proof Network, Davis, Evidence Press, Math Release Atlas, AI Proof Watch, Orchard and TrureTuring) returned no corresponding author/DOI or circulant-rank match. Conjectures.io returned HTTP 522, UnsolvedMath HTTP 429 and the Palomar API HTTP 403; domain searches found no match. No equivalent reversal construction was located in the consulted sources. These bounded screens cannot guarantee chronological priority.

## 2. Mathematical review — pass

An independent reviewer reconstructed the signed-block proof, exact rank by sum/difference coordinates, diagonal isolation, all combinatorial rank bounds and the equivalence condition including transposition, and verified the edge orders. The reviewer found a shorter inequivalence proof via the local row-intersection invariant, independently formalised it (including the literal modulo formula for the circulant), and also checked the published cases by exhaustive enumeration. The main formalisation and that independent module were integrated; no unresolved mathematical objection remains.

## 3. Formal and computational evidence — pass for the reconstructed family

Pinned Lean 4.36.0, mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842. Clean exact nine-module build under `warningAsError`; all 18 audited declarations depend only on `propext`, `Classical.choice`, `Quot.sound`. No proof holes or external hypotheses for the counterexamples. The prior uniqueness cases $n=4,6$ use the published Corollaries 19 and 21 (not claimed newly formalised).

| Assertion | Main Lean declarations |
| --- | --- |
| Real rank of signed block matrices | `ParnasRank.rank_blockMat`, `witness_real_rank` |
| Isolation and rectangle ranks | `ParnasRank.rectangle_ranks_exact`, `isolation_exact` |
| Literal circulant and inequivalence including transpose | `ParnasRank.circleMat_mod`, `base_is_circulant`, `flip_not_circulant` |
| General counterexample | `ParnasRank.counterexample_all_even`, `counterexample_original_ranks` |
| Original rank definitions | `ParnasRank.binary_factorization_iff_rectPartition`, `boolean_factorization_iff_rectCover` |
| Order 2 boundary | `ParnasRank.counterexample_order_two`, `order_two_original_ranks` |

Reproduce the supplemental exact computations from the problem directory:

- `python scripts/verify.py`: all 97 even orders from 8 to 200, exact row/column counts, distinctness, diagonal isolation and pair-intersection count; exact rational rank for 15 paired sizes, order-two example and an unflipped negative control. An independent reviewer checked an additional 671,628 unordered row-pairs for the same range, including the local invariant.
- `c++ -O3 -std=c++17 scripts/check_small.cpp -o /tmp/parnas-small && /tmp/parnas-small`: normalize a full isolation set onto the diagonal. Each off-diagonal pair then has three possibilities. Exhaustively enumerate 3, 729, and 14,348,907 normalized matrices respectively at order 2, 4 and 6. The rank over the finite field of 257 elements equals real rank for these sizes because every integer minor has absolute determinant at most $6^3=216$. Among them 3, 6, 120 respectively have the required rank, and 2, 0, 0 are inequivalent to the circulant under row/column permutations (its transpose is equivalent). These agree with the published uniqueness cases and independently verify the boundary. The checker exits nonzero on any unexpected count.

The finite checks are not a substitute for the universal Lean proof.

## 4. Sources and scope — pass

The original source and later journal version were checked, and the manuscript identifies the prior uniqueness cases separately. The theorem and factorisation bridges use the same domain and definitions.
