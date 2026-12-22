# Verification

The full theorem `ZelinskyTau.conjecture30_literal` directly states that there is a natural-number threshold above which each open interval between consecutive squares contains a natural number divisible by the cardinality of its divisor finset.

Its Lean proof includes the short-interval squarefree existence lemma, scale choice, interval rescaling, prime-factor count, and divisor-count assembly. It assumes no unresolved conjectures.

All five proof modules and the entry point were compiled under Lean 4.36 with mathlib, using the repository-qualified public imports. The axiom audit reports only `propext`, `Classical.choice`, and `Quot.sound`.
