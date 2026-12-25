# Full heterogeneous reverse Rogozin — independent priority/scope check
Date 25 December 2026. Bounded automated search, not human priority certification.

## Exact source and scope
Zhen Fu and Jiange Li, *A reverse entropy power inequality for i.i.d. log-concave random variables*, arXiv:2510.09206v4, revision 9 November 2026. Theorem 1.2/3.4 establishes the sharp comparison for two scalar independent log-concave variables. Remark 1.3 literally says they were unable to establish the corresponding analogs for three or more log-concave variables or in multiple dimensions. The present theorem treats the entire scalar finite-independent-list case, with no equal-peak, i.i.d., common-mode-quantile or symmetry restriction. It does not assert a multidimensional bound, other Rényi orders, Shannon entropy, the discrete analog, or equality characterization. (It proves attainment by independent matched positive exponentials.)
https://arxiv.org/html/2510.09206v4#S1

The source Lemmas 3.5–3.6 give a reverse two-function decreasing-rearrangement comparison by selecting **separate** nested level intervals of a prescribed length and aligning them under reflection and translation, then integrating overlap. This is a genuine antecedent to the present layer-cake/sign-alignment technique, though it does not yield the arbitrary-input nested convolution comparison by iteration (rearrangement of an already-convolved law is not the prescribed sum of exponentials).
https://arxiv.org/html/2510.09206v4#S3

Han, Zhan, Zhou and Zhu, *Sharp Rogers–Shephard inequalities for Rényi entropy*, arXiv:2610.15716v1, Theorem 3 and Proposition 14 establish the signed-copy weighted entropy bound for the same log-concave law (both positive weights), including direct min-entropy proof and equality class by pointwise log-concavity. Their work antecedents the common-quantile/same-law difference ingredient, not the full heterogeneous positive-sum bound.
https://arxiv.org/html/2610.15716v1

Fu and Li, *Rényi entropy increments of weighted log-concave sums and differences*, arXiv:2612.29233v1, 17 Dec 2026, considers weighted sums of two independent copies and weighted differences of two possibly non-identical input vectors with a correction term measuring mismatch. It does not state the all-independent finite scalar list comparison to independently matched exponentials. Its result has different information requirements and includes other Rényi orders.
https://arxiv.org/html/2612.29233v1

## Direct code, issues and PR searches
Re-ran exact paper ID and phrase code searches on ten required mass-solution repos (default-branch GitHub MCP search, cap 10) and broad issue/PR query `"2510.09206" OR "reverse Rogozin" OR "Fu and Li"`. Initial HTTP 429 responses were retried, all results succeeded. Counts:

| Repo | 2510.09206 code | reverse Rogozin code | issues | PRs |
|---|---:|---:|---:|---:|
| the-omega-institute/trureturing | 0 | 0 | 1 | 3 |
| lefttosolve2/open-math-agents | 0 | 0 | 1 | 2 |
| google-deepmind/formal-conjectures | 0 | 0 | 0 | 0 |
| openai/math | 0 | 0 | 0 | 0 |
| LuminaBench/solved-conjectures | 0 | 0 | 0 | 0 |
| 1337isnot1337/solved-conjectures | 0 | 0 | 0 | 0 |
| DannyExperiments/Resolved-Open-Problems | 0 | 0 | 0 | 0 |
| kolinhuang0427/open-math-results | 0 | 0 | 0 | 0 |
| frenzymath/Rethlas_results | 0 | 0 | 0 | 0 |
| MColbrook/AIM | 0 | 0 | 0 | 0 |

All issue/PR hits were false positives from tokenized author surnames. Trure issue #34739/PR #34814: Chen–Fu–Li–Wang centralization CRT bijection; PR #22751 Gaussian quantum Bernoulli noise walk; PR #12986 mesh-pattern equidistribution. Open-math-agents issue #235349 and PR #217899 independent inner functions on unit disk, PR #307808 isometric Hardy-space embedding. None contain literal phrase/paper-ID matches in returned title/body or concern this problem.

Additional primary-source searches for exact "reverse Rogozin", "Fu Li reverse Rogozin arbitrary number non identically distributed log-concave exponential sums", "reverse Rogozin asymmetric Laplace hypoexponential convolution peak inequality arbitrary independent", and "hypoexponential third derivative log density concave level sets exponential sum reflection" found the exact original source, its commentary/index pages and distinct Shannon-entropy work. No matching all-independent scalar result found. Third-party commentary criticizing an earlier version of the two-function proof is not treated as a refutation; v4 uses separate anchor intervals, and the present proof uses neither their lemma as a premise nor any Fradelizi–Guédon localization premise.

Conclusion: bounded search supports treating the full heterogeneous theorem as a candidate new result; priority remains provisional (unindexed branches/works, unpublished results, keyword variation and search index limits).
