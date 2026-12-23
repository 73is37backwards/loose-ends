# Verification

## Question and priority

Zelinsky's [Conjecture 30 (2002), p. 8](https://cs.uwaterloo.ca/journals/JIS/VOL5/Zelinsky/zelinsky9.pdf#page=8) concerns the open interval between consecutive squares for every sufficiently large integer. Conjecture 31 is the separate all-integer assertion with inclusive endpoints. The proof here resolves only Conjecture 30. A renewed literature search of the question, refactorable-number terminology, OEIS A033950, published work and public proof registries found no prior explicit complete resolution; this does not establish absolute priority. The manuscript cites the classical context of short-interval power-free values (Nair and the Filaseta–Graham–Trifonov survey); the particular interval lemma used in this proof is proved in full rather than assumed.

## Mathematical and formal checks

Reconstructing the argument from the original question confirms the odd-number count, both square-divisor estimates and their strict comparison, the covering by adjacent exponential scale intervals, the floor inequalities locating the constructed integer strictly between squares, and the final bound on its divisor-count exponent. The explicit sufficient threshold is not claimed to be optimal.

- `OddSquarefreeInterval.odd_squarefree_interval`: literal odd squarefree interval lemma.
- `ZelinskyTau.interval_scale`: floor and strict endpoint inequalities.
- `ZelinskyTau.refactorable_of_squarefree`: exact divisor count and divisibility.
- `ZelinskyTau.conjecture30_explicit`: the manuscript's exact sufficient threshold, $2^{4\cdot2^{40}}$.
- `ZelinskyTau.conjecture30_literal`: original existential statement, with the cardinality of the natural divisor finset.

All five proof modules and the entry point compiled in Lean 4.36 with the repository-qualified public imports and warnings treated as errors. Both endpoints report exactly `propext`, `Classical.choice`, and `Quot.sound`. No external analytic premise or unresolved conjecture is used. The baseline repository-wide build and axiom audit also passed on [main 679ba29](https://github.com/73is37backwards/loose-ends/commit/679ba294a4f650b8e1d6599c70c024109874dbdb), [CI 51320644930](https://github.com/73is37backwards/loose-ends/actions/runs/51320644930). The revised explicit declaration is additionally registered in the repository axiom audit.

## Reproduction

Run `python3 scripts/check.py` from this problem directory. The standard-library checker passed 52,581 admissible odd-squarefree short-interval checks up to 200,000, 15,450 exact floor/endpoint scale checks, and 9,961 exponent inequalities for $40\le j\le10000$. It rejects the weaker claim that a nonempty interval must contain an odd squarefree integer, using (8,9]. These tests are supplemental; the universal statement is proved in Lean.

The revised two-page manuscript was built twice from the exact TeX source with Tectonic, references resolved and both pages visually inspected. The previous PDF also matched the text of a fresh build. The human author remains marked as draft under independent author review; that review has not yet been completed.

The [exact PR #89 CI run](https://github.com/73is37backwards/loose-ends/actions/runs/51355582254) passed the full build and the 456/456 standard-axiom audit, including both Zelinsky declarations. The merged files were byte-for-byte identical to the reviewed artifacts.
