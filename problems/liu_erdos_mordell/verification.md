# Verification record

## 0. Candidate selection — pass

Two proposed sharpenings are algebraically equivalent. The new family uses ordinary right triangles and the exradius simplification $r_b+r_c=b+1$, so rational bounds on square roots give strict counterexamples for every real height $t\ge7$. This is an elementary structural proof, not a computational counterexample search.

## 1. Statement and priority — pass for the stated scope

Jian Liu, *A geometric inequality in triangles and its applications*, International Journal of Geometry 11(3) (2022), 134–152, [original PDF](https://ijgeometry.com/wp-content/uploads/2022/06/9-134-152.pdf). Conjectures 4.1 and 4.3, equations (4.4) and (4.6), printed p. 151; definitions p. 134 and p. 150. The exact inequalities apply to every interior point of every triangle; no acute-angle restriction. Our explicit family disproves both, after proving their equivalence. No claim is made about Conjectures 4.2, 4.4–4.6 or about the classical Erdős–Mordell inequality.

Priority search, 23 December 2026: original title, author, conjecture numbers and equation numbers, exradii/median/triangle combinations, Erdős–Mordell and Chinese-language variants. Direct searches across the ten high-volume stores in PRIORITY.md (code, issues, PRs and commits, plus relevant active branch queries) yielded no matching proof, only the classical inequality in DeepMind Formal Conjectures (Erdős #898) and unrelated results. Direct 17 accessible registry/catalogue pages (including TrureTuring's full public catalogue, ProofXiv, Palomar, Is It Solved, Trough, Left to Solve, Open Proof Network, Davis, Evidence Press, Math Release Atlas, AI Proof Watch, Orchard, aiXiv) found no match; Conjectures.io HTTP 522, UnsolvedMath HTTP 429. Direct Palomar machine API revision 4035 (4,099 results / 3,113 projects) yielded no results for Jian Liu, exact title, Liu 2022 triangle or exradii; the single broad Erdős–Mordell hit was unrelated (PALOMAR-2026-12-15-000018). Liu's 2023 paper [DOI 10.28919/aia/8232](https://doi.org/10.28919/aia/8232) cites the 2022 paper's different median bound; a 2024 paper citing it has inaccessible full text. No earlier matching refutation was located; the search is bounded and does not guarantee priority.

## 2. Mathematical review — pass

Two independent mathematical reviewers reconstructed the proof from the original question: the first verified an explicit oblique triangle, the exact interior coefficients, median/exradius definitions and both strict bounds; the second verified the stronger uniform right-triangle family, including the endpoint $t=7$, and the exact rational constants $5929/11526$ and $8218/16333$. Both independently confirmed that segment distances, if used instead of side-line distances, only increase the denominator. The proof developer and root verified the source and final paper. No unresolved mathematical objection remains.

## 3. Formal and computational evidence — pass

Pinned Lean 4.36.0, mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842. Clean exact three-module build under warningAsError; all 11 audited declarations use only `propext`, `Classical.choice`, `Quot.sound` with no proof holes or external axioms. The Euclidean length is defined as the square root of the squared coordinate differences, and the distance-to-line formula is proved to be the attained minimum of that Euclidean length. Exradii are expressed by the classical area/semiperimeter formulas. Positive barycentric weights and positive area are verified.

| Assertion | Exact declaration |
| --- | --- |
| Euclidean distance to side line | `LiuGeometry.lineDist_minimum` |
| Equivalence of conjectures for nondegenerate triangles | `LiuGeometry.rhs_equiv_general` |
| Uniform right-triangle family | `LiuGeometry.right_family_refutation` |
| Both bounds and interior/exradius identities | `LiuGeometry.right_family_left`, `right_family_rhs`, `right_inside`, `right_exradii_sum` |
| Independent explicit oblique counterexample | `LiuGeometry.literal_refutation`, `left_bound`, `right_bound` |

Run `python scripts/verify.py` (mpmath, 75 digits). Exact rational bounds, barycentric coefficients, and independently evaluated distances pass; original oblique certificate $L=2.00982157924318\ldots<K=2.01196931515569\ldots$ and a boundary mutant rejected. Exact rational checks of both new coefficients and 1,028 right-triangle parameters, including $t=7$ and $t=10^{19}$, all passed. A separate reviewer independently checked 1,018 parameters from $t=8$ to $10^{19}$ and verified the strengthened endpoint algebraically. Computations supplement the universal Lean proof.

## 4. Manuscript and repository — pass

Final TeX compiled twice, no warnings; both PDF pages visually inspected. The strengthened uniform family is the main result; the initial oblique certificate is retained as a separate formal and numerical control. The original source definitions, exact conjecture scope and final theorem agree. No human authorship claimed.

## 5. Release

Local gates pass for the stated scope. Repository-level CI and global axiom checks must pass on final PR head before merge.
