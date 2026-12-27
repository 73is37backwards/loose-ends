# Independent final priority refresh (2026-12-27)

**Scope.** Nontrivial balanced β(R), R≥2, Bannai–Noda Problem 3; nontrivial perfect codes in odd graphs with radius ≥2 (new branch: odd radius ≥3), Godsil §9. Searches are bounded negative evidence, not proof of chronological priority.

## Primary-source/version check

- [Bannai–Noda 1404.3821](https://arxiv.org/abs/1404.3821), latest v2, 18 March 2015; journal DOI 10.1016/j.disc.2016.03.020 (2016). Already-known R≡2 mod4, including R=2, credited to Noda 2001 DOI 10.1006/eujc.2000.0424, as cited in §6.
- [Etzion–Zhang–Zhong 2609.23128](https://arxiv.org/abs/2609.23128), latest v5, 19 November 2026: ordinary Johnson metric-perfect codes; mathematical antecedent for even odd-graph radii and localization/analytic strategy, not an earlier exclusion of the balanced β(R) / remaining odd-radius statement.
- [Burkey–Martin–Oulon 2610.33869](https://arxiv.org/abs/2610.33869), latest v1, 24 October 2026: homotopy in distance-regular graphs and folded Johnson graph identification, not an odd-radius code nonexistence proof.
- Recent general searches by original authors, problem/identifier and equivalent wording (`"Bannai" "Noda" "beta" "design" nonexistence balanced problem 3 2026`, `"1404.3821" "β-design" solution nonexistence 2026`, `"perfect codes in odd graphs" Godsil solved 2026`, `"diameter-perfect" "odd graphs" Etzion conjecture solution 2026`, `"odd graphs" "perfect codes" "nontrivial" 2026 mathematical proof`, `"Godsil" "perfect" "odd graphs" 2026 2025 nonexistence codes`) found no later full matching solution. The 2024/25 survey *Completely Regular Codes and Equitable Partitions* and earlier work on radius one are relevant background, not identified matching resolutions. MathDB [351808](https://mathdb.com/p/351808/nonexistence-conjecture-for-diameter-perfect-codes-in-johnso) indexes the broader Etzion diameter-perfect Johnson conjecture; search snippet is a problem record, not a proof.

## Direct GitHub checks (official connector)

Every repository below responded successfully to direct metadata retrieval. Exact repository IDs and default branches:

| Repository | ID | Default branch |
|---|---:|---|
| the-omega-institute/trureturing | 1296799024 | dev |
| lefttosolve2/open-math-agents | 1471973920 | main |
| google-deepmind/formal-conjectures | 982001159 | main |
| openai/math | 1407950271 | main |
| LuminaBench/solved-conjectures | 1473740271 | main |
| 1337isnot1337/solved-conjectures | 1462295748 | main |
| DannyExperiments/Resolved-Open-Problems | 1476020520 | main |
| kolinhuang0427/open-math-results | 1473689395 | main |
| frenzymath/Rethlas_results | 1245656569 | main |
| MColbrook/AIM | 1358532510 | main |
| aadrianvv/kiwi-math-slopdrop | 1490945396 | main |
| tomato414941/truth-mines | 1477758889 | main |
| mxym/math | 1408056642 | main |
| alexlegeartis/MathNotSlop | 1483875238 | main |
| VladimirReshetnikov/ProveIt | 1313977874 | main |
| Horace-Maxwell/ai4math-results | 1388342419 | main |
| wray-lee/oeis-conjectures-lean | 1474419247 | main |
| vexpaer/justsomepaper | 1474654510 | main |

Combined default-branch code searches explicitly scoped to these 18 repositories returned zero for `1404.3821`, `"perfect codes in odd graphs"`, `"2609.23128"`, `"β-design"`, and `"beta-design"`. `Bannai Noda` and `"Bannai" "Noda"` returned two unrelated code files. Scoped issues and all-state PR searches returned zero for `1404.3821`, `Bannai Noda`, `"perfect codes in odd graphs"`, `"2609.23128"`. Separate scoped **open** and **closed** PR calls returned zero for each of those four aliases and `"Godsil" "odd graph"`; `"balanced beta"` returned one unrelated open PR and four unrelated closed PRs. Broader aliases `"β-design"`, `"beta-design"`, `"diameter-perfect"`, `"Godsil" "odd"` gave unrelated topics. Unscoped global search also used `10.1016/j.disc.2016.03.020`, `Godsil odd graph perfect code`, `balanced beta design`, `odd graph perfect code`, `beta design nonexistence`, in addition to the identifiers and author pair; broad searches have noisy word-by-word matches, with no identified relevant proof.

For branch names, 35 direct queries (godsil, bannai, 1404.3821, odd-graph, beta-design) across the-omega-institute/trureturing, lefttosolve2/open-math-agents, google-deepmind/formal-conjectures, LuminaBench/solved-conjectures, 1337isnot1337/solved-conjectures, tomato414941/truth-mines, and kolinhuang0427/open-math-results all returned no branch matches. This is a branch-name check, not an exhaustive text scan of every branch with an arbitrary name.

### Disambiguated actual matches

- [TrureTuring Godsil 2017 problem dossier](https://github.com/the-omega-institute/trureturing/blob/5e2d06133bfc4b6d1fb837360f8a722bd989a11b/Problems/godsil-2017-conference-graph-sedentariness.md), blob e2b64673e10cb48247c4c3577589e8e04f7e285e, and PR #26381: conference-graph quantum-walk return probabilities (arXiv:1710.11192v1), not the 1995 odd-graph code question.
- [Left to Solve H1](https://github.com/lefttosolve2/open-math-agents/blob/523901643ec195c5cb00c555408b9d42a61b1293/proofs/arxiv-2504.17184.R1.H1.lean) blob 53f10230b31ec91c3299a6b634ce9136e6190159; [H2](https://github.com/lefttosolve2/open-math-agents/blob/523901643ec195c5cb00c555408b9d42a61b1293/proofs/arxiv-2504.17184.R1.H2.lean) blob 470f12bf3f5fe49dae48acdf187384ce8c1f5b31: Bannai–Kurihara–Nozaki spherical stiff configurations. Search matched `nodal`, not Noda. Fresh retry showed these same files at head 022cbaa4881ecadb2934fee499cb9157609a5052 with corroborating excerpts.
- [Left to Solve perfect odd B_h sets](https://github.com/lefttosolve2/open-math-agents/blob/523901643ec195c5cb00c555408b9d42a61b1293/statements/perfect-odd-bh-sets-kovacevic.lean), blob 18f5bfeb4598e9422e2db0697e07f0707e9a7f3e: Kovačević's additive finite-abelian-group problem, not Johnson.
- [TauCeti association-scheme roadmap](https://github.com/TauCetiProject/TauCetiRoadmap/blob/1852cceb1965a96373e2af63428c77d65811df94/TauCetiRoadmap/AssociationSchemes/README.md), blob 26f752e40ea91abf6ac49cf94c7e2a122a520f85: classical eigenmatrix/counting definitions and examples, no odd-radius exclusion.
- [Formal Conjectures PR #5204](https://github.com/google-deepmind/formal-conjectures/pull/5204) concerns the Petersen colouring conjecture, not code perfection.

**Limitations.** The connector's metadata returned null for code-index availability. Successful exact searches do not guarantee indexing of all files; global broad search is noisy and only bounded counts were returned. Several initial code searches encountered 429/rate-limit or timeout; targeted exact scoped retries succeeded. Direct opens of the TrureTuring web catalog/dossiers and MathDB listing failed twice with temporary web session-storage unavailability; this refresh did not claim those web catalogs were checked. The earlier team source/registry audit is separate. No human peer-review or absolute priority claim is supported by this search.

## Supplementary stores

Direct combined scoped code, all-state PR and issue searches for `1404.3821`, `"perfect codes in odd graphs"`, `"2609.23128"`, and `Bannai Noda` all returned zero across the following additional 13 repositories: the-omega-institute/trureturing-requests, the-omega-institute/trureturing-mdbook, OpenRSI-Foundation/physics-commons, Okidoki9903/unsolved-science, cyanseek/VibeMath, mrconter1/vibemathed, alvarlaigna/awesome-ai-math, Leo66Gao/solved-conjectures, graph-theory-AI/Graph-Theory-LLM-Proofs, facebookresearch/atlas-lean, TauCetiProject/TauCeti, TauCetiProject/TauCetiRoadmap, google-deepmind/formal-papers-2026. `"balanced beta"` returned no code or PR match and 12 unrelated physics/entropy/Green-function issues. This is supplementary scope rather than a claim that every repository's full content was indexed.
