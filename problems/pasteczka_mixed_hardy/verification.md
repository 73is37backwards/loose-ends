# Verification record

## 0. Candidate selection — pass

An elementary use of the Maclaurin inequality reduces the entire pending parameter range of the Carlson–Meany–Nelson means to a power mean of order $s/k<1$. This exploits the subset structure rather than analysing isolated cases; the boundary sharp constant follows from a marked-subset double count and the harmonic sequence.

## 1. Statement and priority — pass for the stated scope

P. Pasteczka, *On some Hardy type inequalities involving generalized means*, Publ. Math. Debrecen 87(1–2) (2015), 167–173, [DOI 10.5486/PMD.2015.7112](https://doi.org/10.5486/PMD.2015.7112), definition p. 169 and remaining region Section 3.1 p. 172. The 2013 preprint is arXiv:1304.7448. For $k\ge2$, the pending region is $1<s<k$, $q\le0$. The exact definition uses all $k$-subsets if $n\ge k$, and the inner mean alone if $n<k$. The endpoint $q=-\infty$ is the minimum and is covered. Earlier Hardy and non-Hardy regions in Corollary 1 are cited, not newly proved. The sharp upper value is exact for $q=0$ only.

Priority search, 23 December 2026: original DOI/title, arXiv ID, author, Maclaurin, Hamy, mixed power means, Carlson–Meany–Nelson and Hardy–Landau aliases. The primary closest prior paper [Pasteczka (2021), DOI 10.7153/mia-2021-24-60](https://files.ele-math.com/articles/mia-24-60.pdf), p. 881, states the remaining two-element region. However Lemma 7, p. 882, compares the distinct-pair and all-pair means, immediately implying Hardy existence for $k=2$; Lemmas 6–8 also imply sharpness for $q=0$ since the omitted diagonal term is $O(n^{s-2})$ on the scaled harmonic test. We credit these implicit prior consequences; the new general region is $k\ge3$. The 1998 Čižmešija–Pečarić mixed means use prefixes and integral variants, not these fixed-size subsets. The 1926 Landau primary citation [DOI 10.1112/jlms/s1-1.1.38](https://doi.org/10.1112/jlms/s1-1.1.38) corrects the date appearing in the bibliography of the 2015 paper. Primary citations and earlier cases were cross-checked. Direct code, issues and PR searches across ten high-volume stores found only unrelated results (including a TrureTuring Tóth problem and earlier Left to Solve Gini mis-statement). Direct recursive HEAD tree searches of the ten main solution stores plus three aggregators returned no corresponding paths. TrureTuring HEAD 982f7235…: full Blueprint (52,159), D5 (34,356), Library (4,707), Problems (3,224) and src (15) no match; Left to Solve HEAD a233482d… statements (52,428) no match, proof tree truncated at 74,158 paths. OpenAI math and Lean subtrees truncated with no match. Seventeen directly fetched public registries/catalogues (including Palomar landing page, ProofXiv, aiXiv, Is It Solved, Trough, Left to Solve, Open Proof Network, Davis, Evidence Press, Math Release Atlas, AI Proof Watch, Orchard, TrureTuring, Clopen), plus domain searches including Hexagon, found no matching general proof. Conjectures.io HTTP 522, UnsolvedMath HTTP 429; the Palomar API returned HTTP 403 at root during this research session. These searches are bounded and do not guarantee chronological priority.

## 2. Mathematical review — pass

An independent reviewer reconstructed the marked-subset identities and reversed Chebyshev proof of Maclaurin, the Hardy–Landau constant from weighted Jensen and midpoint-sum estimates, the $n<k$ convention, the minimum endpoint, and the sharp harmonic test. The interplay with the 2021 lemmas and the 1926 reference was checked explicitly and corrected in the manuscript. The original source and Lean statement agree; no unresolved mathematical objection remains.

## 3. Formal and computational evidence — pass

Pinned Lean 4.36.0, mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842. Clean exact seven-module build, all 27 headline declarations under warningAsError and only `propext`, `Classical.choice`, `Quot.sound` axioms. The needed classical Maclaurin and Hardy–Landau inequalities are formalised internally. The new region and sharp constant are verified without external hypotheses; the older classifications cited in the corollary are not asserted as newly formalised.

| Assertion | Exact declaration |
| --- | --- |
| Maclaurin | `PasteczkaHardy.maclaurin_proved` |
| Pointwise mixed mean bound | `PasteczkaHardy.mixed_mean_bound` |
| Sharp power Hardy–Landau inequality | `PasteczkaHardy.hardyLandau_proved` |
| Hardy inequality for remaining region | `PasteczkaHardy.pasteczka_remaining_cases_unconditional`, `pasteczka_original_hardy_property` |
| Exact optimum at $q=0$ | `PasteczkaHardy.sharp_hardy_constant_zero` |
| Minimum inner mean | `PasteczkaHardy.pasteczka_negative_infinity` |

Run `python scripts/verify.py`: 7,107 exact rational checks, 1,296 finite mean comparisons at 50-digit Decimal arithmetic, 20 asymptotic harmonic tests and four negative controls. All passed, including independent rerun; these finite checks supplement the universal Lean proof.

## 4. Manuscript and repository — pass

The final TeX was compiled twice and all three pages visually inspected, with no build warnings. The proof explicitly attributes the two-element consequences to the 2021 paper and states the new general region; the exact scope of sharpness is $q=0$. The definitions, fallback, endpoint and bounds agree between the paper, index and Lean. No human authorship claimed.

## 5. Release

The local gates pass for the stated scope. Repository-level CI and global axiom checks must pass on final PR head before merge.
