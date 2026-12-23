# Verification record

## 0. Candidate selection — pass

The Muttika hypotheses (2023) admit a single explicit counterexample. The underlying algebraic obstruction starts from the prime factorisation of $n$ and a minimum valuation of $q-1$. The argument gives a complete classification for finite products of cyclotomic polynomials, with a stronger theorem excluding any prescribed finite set of prime bases. This meets the elegant elementary insight filter, rather than relying on a finite search.

## 1. Statement and priority — pass for the stated scope; limitations recorded

- [Zelinsky (2002), Theorem 54, p. 14](https://cs.uwaterloo.ca/journals/JIS/VOL5/Zelinsky/zelinsky9.pdf) asserts existence of infinitely many $n$ for every integral polynomial. The constants ±1 already refute the literal universal assertion; the manuscript gives a nonconstant exclusion and broader classification. Lauer's 2014 master's thesis, p. 46, identified a gap according to Muttika (2023), p. 7; its full text was not retrieved.
- [Abel–Lauer–Redi (2021), DOI 10.12697/ACUTM.2021.25.07](https://doi.org/10.12697/ACUTM.2021.25.07), pp. 109, 111, 113–114, 116–117, identifies the proof gap, proves the positive cases, gives the two-prime sufficiency criterion and the infinitude dichotomy for unit constant term, and explicitly lists the quadratic as empirically excluded through $10^8$. Its general type-II questions are not claimed solved.
- [Muttika (2023)](https://dspace.ut.ee/bitstreams/df20b790-5ecb-488b-99e6-202b65ac8a7a/download), printed pp. 10–11 (PDF pp. 11–12), poses Hypotheses 2.1 and 2.2 exactly as stated (the latter has a harmless stray letter in the phrase introducing the form). The full text, including the primary source's footnote on p. 4, was checked: it mentions a paper in preparation about an unnamed negative-only class of polynomials. No matching paper or precise class was located, so we make no chronological priority claim over that announcement. The positive-witness refutations of Muttika and the complete product criterion are the focus.
- Crossref confirms article date 21 June 2021, pages 107–117 and the three authors; zbMATH review Zbl 1481.11004 confirms the positive case and open questions. OpenAlex W3190953823 and Crossref show zero indexed citations (23 December 2026; the 2023 thesis is not reflected in those counts). Spiro's 1981 UIUC dissertation on frequency of divisibility by polynomial values was found by title but its full text was unavailable; the 1986 article on coprimality asymptotics does not establish a matching result.

Priority screens (23 December 2026, both before and after the final theorem): original titles, author names, DOI, exact hypothesis numbers, relative tau-number and divisor-count aliases, cyclotomic products, fixed-prime-support reformulations, exact quadratic, and Estonian language variants. Direct GitHub issue/PR and commit queries over the ten named solution stores in PRIORITY.md; direct default-branch recursive tree screens over all ten and three aggregator repos; complete pinned TrureTuring Blueprint, D5, Library, Problems and src trees (head fb66a6814907cc213f750036a44587cc3c5f91ba) and public atlas of 3,007 results; exact code queries for Muttika, Muttika/divisor, Muttika/Zelinsky and fixed support/refactorable yielded no relevant match. Other Zelinsky results concern distinct questions. Direct Palomar registry-wide API at revision 4033 (4,099 results / 3,113 projects) yielded no result for Muttika, Muttika 2.1, Muttika 2.2, Lauer or relative tau numbers; refactorable, Zelinsky and cyclotomic/divisor searches gave unrelated results. Direct registry pages and domain searches (ProofXiv, aiXiv, Is It Solved, Trough, Left to Solve, Open Proof Network, Davis, Evidence Press, Math Release Atlas, AI Proof Watch, Orchard, Hexagon, OEIS, arXiv and others in PRIORITY.md) gave no matching refutation or product classification; Conjectures.io returned HTTP 522, UnsolvedMath returned HTTP 429; JS-only indexing and truncated large tree listings limit search coverage. The unrelated missing-quotient conjecture C42 was abandoned because OEIS A036763 already records its resolution.

This is a bounded search, not proof of priority. The closest known positive results are ALR's two-prime criterion and infinitude dichotomy, cited explicitly. No precedence is claimed over the undefined negative-only class from the 2023 footnote or the inaccessible dissertation. No claim is made to solve the coefficient-only classification of all type-II polynomials.

## 2. Mathematical review — pass

Two independent mathematical reviews and a distinct statement/formalisation review reconstructed the exclusion and both constructive directions, including primes dividing cyclotomic indices; empty and repeated families; prime-power and index-one cases; gcd with two common primes and the exceptional prime-order bound; residue-class coprimality and Dirichlet's theorem; the explicit Muttika witness; arbitrary finite prime support including the empty set; quadratic reciprocity and the fourth-power argument. The independent reviewers checked original printed pp. 10–11 and corrected the prior-work description and attribution to ALR Theorem 3 and Prop. 1/Remark 2. The final finite-support extension received a separate cold mathematical and formal check. No unresolved mathematical objection remains. The paper's prescribed-valuation construction and Lean's equivalent gcd-two construction yield the same classification.

## 3. Formal and computational evidence — pass

Pinned Lean 4.36.0, mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842. Clean exact local build of all six repository modules from source under warningAsError; 16 headline axioms audited, every list exactly propext, Classical.choice, Quot.sound. No external assumptions or proof holes; Dirichlet, quadratic reciprocity, cyclotomic root characterisation and the other standard results are from mathlib.

| Manuscript | Exact declaration |
| --- | --- |
| Theorem 1 and literal Zelinsky assertion | TauCyclotomic.quadratic_only_one; TauCyclotomic.zelinsky_theorem_54_false |
| Theorem 2; Corollary 1 | TauCyclotomic.cyclotomic_only_one; TauCyclotomic.classification |
| Lemma 2 | TauConstruction.prime_set_criterion; TauConstruction.prime_set_infinite_criterion |
| Theorem 3; Corollary 2 | TauConstruction.classification; TauConstruction.only_one_of_not_admissible; TauConstruction.empty_product_only_one |
| Theorem 4; both exact thesis hypotheses | TauCyclotomic.MuttikaQ_no_powers23; TauCyclotomic.MuttikaWitness_dvd; TauCyclotomic.muttika_hypothesis_2_1_false; TauCyclotomic.muttika_hypothesis_2_2_false |
| Theorem 5 | TauSupport.no_fixed_support |

Run from the problem folder, with Python and SymPy 1.14.0:

- `python scripts/check.py`: 2,308 sieve cross-checks, 1,919,936 mixed-index exclusion tests, 1,716 exact residue-order tests including 77 with q dividing m, 13,962 positive-family checks, two negative controls.
- `python scripts/check_products.py`: all 833 distinct families of 1–3 mixed indices up to 36. 355 affirmative families construct and check actual distinct prime bases; 478 negative families tested each n from 2 through 10,000 (4,779,522 finite checks).
- `python scripts/check_muttika.py`: exact modular witness, 5,184 even-exponent residue tests, deliberately changed base loses the required root.
- `python scripts/check_support.py`: 163 finite prime-support constructions and residue/order checks.

These finite checks supplement, rather than substitute for, the universal Lean proofs.

## 4. Manuscript and repository — pass

Two pdflatex runs on the final source, no build warnings; all five exact PDF pages visually inspected. Reviewed the final prose and statement/Lean mapping, corrected prior-work attribution, checked the modular table independently, and used no unsupported GitHub math macros. No human author claimed. Independent reviewer additionally inspected all pages before the final reviewed finite-support addition. The PDF and source are paired.

## 5. Release

Local review gates above pass for the precisely stated scope. Repository-level CI and its axiom audit must pass on the final PR head before merge.
