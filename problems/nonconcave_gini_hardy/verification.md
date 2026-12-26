# Verification record

References to this result's paper (its sections, lemmas and theorem numbers) are to the archived version: [paper.pdf](https://github.com/73is37backwards/loose-ends/blob/fe60fc6a7b565488b662e4ff084632d71a43ce5a/problems/nonconcave_gini_hardy/paper.pdf).

## 0. Candidate selection — pass

Determining the exact Hardy constant of nonconcave Gini means is a complete open region in the established Hardy-means programme. The independent proof finds a homogeneous potential that telescopes and gives a full exact formalization. A later scrutiny of the 2022 antecedent identified a direct implicit deduction of the same sharp value, so the contribution is the independent proof and formalization rather than the priority of the formula.

## 1. Statement and priority

**Correction, 26 December 2026.** The search described below missed an earlier result: Wu (16 November 2026) had already published the same constant with the same kind of potential. The [problem page](README.md#prior-work) gives the reference and says what is left as new.

The primary source is Zsolt Páles and Paweł Pasteczka, *Estimating the Hardy constant of nonconcave Gini means*, Math. Inequal. Appl. 26 (2023), 195–203, [DOI 10.7153/mia-2023-26-15](https://doi.org/10.7153/mia-2023-26-15), exact definition (2.2), printed p. 198 (arXiv:2112.01976v1, December 2021, p. 4). The paper explicitly says the exact value remains unknown for $\max(p,q)<0$, while the harmonic-sequence limit supplies a lower bound. The present theorem proves the optimal constant in the infinite Hardy inequality for all positive summable sequences, for every $p,q<0$ in either order, including $p=q$. The printed diagonal condition in the displayed lower-limit formula reads $p=q=0$; the diagonal is proved independently here. The Hardy-property criterion (2015) and the concave range (2016, DOI 10.7153/mia-19-84) are earlier results. The 2024 paper [DOI 10.2478/amsil-2024-0004](https://doi.org/10.2478/amsil-2024-0004), pp. 79–80 and Theorem 4.4, generalises the concave-majorant upper-bound method, not the exact negative quadrant.

Priority search, 23 December 2026: exact ID, DOI, title, author names, negative parameters, Gini Hardy constant, telescoping potential and nonconcave mean synonyms. Direct issue/PR and code searches of ten main solution stores found only an unrelated Tóth problem in TrureTuring and the exact Left to Solve entry [arxiv-2112.01976](https://lefttosolve.com/p/arxiv-2112.01976). That entry, PR 130640 of 3 December 2026, has an explicit 13 December statement audit: the proof formalises the previously proved Lemma 3.1, not the open Hardy constant. Direct recursive HEAD tree searches of ten stores plus three aggregators located no other matching work: TrureTuring HEAD 982f7235… (Blueprint 52,157; D5 34,355; Library 4,707; Problems 3,224; src 15) and two Gini dossiers concern Grünwald–Páles fixed-variable endpoint/stationary tests (arXiv:2408.07658), not prefix sums or Hardy constants. Left to Solve HEAD daa259c4… statement/proof paths match only the reviewed mis-statement (large proof tree truncated); OpenAI math and its Lean tree are truncated, no matching path found. Seventeen directly fetched public registries/catalogues (including Palomar landing page, ProofXiv, aiXiv, Is It Solved, Trough, Left to Solve, Open Proof Network, Davis, Evidence Press, Math Release Atlas, AI Proof Watch, Orchard, TrureTuring, and Clopen) and domain searches including Hexagon found no equivalent exact Hardy constant. Conjectures.io returned HTTP 522, UnsolvedMath HTTP 429; direct Palomar API was unavailable to the root (403). These are bounded searches, not a proof of chronological priority. Priority correction (23 December 2026): a further independent reviewer checked [Pasteczka 2022, Proposition 4.4 and the proof of Theorem 4.5, pp. 1062–1063](https://doi.org/10.7153/mia-2022-25-65). The intermediate inequality preceding the stated weaker bound, followed by Jensen for the power $1-p>1$ with probabilities proportional to $x_n$, gives the exact same constant. This implication also follows directly by applying the classical weighted Hardy inequality to transformed weights $x_n^p$ and inputs $x_n^{1-p}$. Therefore the 2023 open formulation remained explicit, but the result was an implicit consequence of 2022. We credit this antecedent and make no first-proof or new-formula claim. The potential proof developed here is independent and fully formalised.

## 2. Mathematical review — pass

An independent reviewer reconstructed the potential derivative, scalar maximum and both cases of affine-ratio monotonicity, first-step identity, positivity, telescoping and limit passage, and compared the source question with the exact formal statements. Independently developed modules verify the harmonic lower bound, finite/infinite equivalence by arbitrarily small summable tails, and diagonal upper/lower bounds by continuity and comparison. The scalar identities and the strict parameter hypotheses were checked, including the case of equal parameters and the swapped order. No unresolved mathematical objection remains.

## 3. Formal and computational evidence — pass

Pinned Lean 4.36.0, mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842. Clean exact nine-module build under `warningAsError`; all 20 audited declarations use only `propext`, `Classical.choice`, `Quot.sound` with no proof holes or external hypotheses.

| Assertion | Main Lean declarations |
| --- | --- |
| Scalar maximum and step inequality | `GiniHardy.H_max`, `F_le_one`, `step`, `first_step` |
| Telescoping and upper bound | `GiniHardy.finite_power_bound_with_V`, `infinite_power_bound` |
| Sharp harmonic lower bound | `GiniHardyLower.normalized_tendsto`, `scaled_trial_tendsto`, `sharp_lower` |
| Infinite lower bound and least constant | `GiniHardy.finite_of_infinite_bound`, `optimal_infinite_hardy_constant` |
| Diagonal continuity, comparison and sharpness | `GiniHardy.parameter_G_limit`, `parameter_C_limit`, `power_le_diagonal`, `optimal_diagonal_finite`, `optimal_diagonal_infinite` |
| Exact original definitions and both parameter orders | `GiniHardy.optimal_gini_finite`, `optimal_gini_infinite` |

Run `python scripts/verify.py` (mpmath, 70-digit arithmetic): 1,440 independent random sequences across varied negative parameters, including nearly equal and large magnitudes; 30,403 prefix checks, seven harmonic convergence controls; the smaller constant $1.4$ for $p=-1,q=-2$ is rejected. The checks include the sign of the individual potential-step residual. These finite numerical checks supplement the universal proof.

## 4. Scope and references — pass

The proof covers the exact original mean and optimal constant on the complete negative quadrant, not merely finite samples. Primary references are checked, the 2022 implicit deduction is stated, and earlier results and the printed diagonal typo are distinguished.
