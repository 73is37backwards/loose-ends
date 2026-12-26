# Repeating interior blocks in sum-dominant sets

**Source:** [Chu–Luntzlara–Miller–Shao, §6](https://math.colgate.edu/~integers/uproc5/uproc5.pdf).  
**Status:** Partial; questions 1, 2 and 4 addressed in the stated scopes.

## Statement and result

Question 1: the gain per gap is unbounded, in particular exceeding 1.2; exact rational ratios are not classified. Question 2: one gap may yield positive initial gain, but eventual defects are constant for short or symmetric interior blocks. Question 4: an exact criterion, computable from eventually affine cardinalities, for whether a given block is interior; the sets that have an interior block are not described structurally.

## Prior work

The archived paper distinguishes these results from the earlier refutation by Kumar–Mohan–Pandey (2024). A literature screen located no matching earlier result within this scope; priority is not guaranteed.

## Verification and files

Lean checks the identities, the examples, the existence of the affine formulas, the criterion, and the eventual slopes as explicit cell counts. Computability of the intercepts is proved in the archived paper and implemented in Python.

[Archived paper](https://github.com/73is37backwards/loose-ends/blob/fe60fc6a7b565488b662e4ff084632d71a43ce5a/problems/mstd_interior_blocks/paper.pdf) · [Lean](lean/) · [Technical notes and original checked sources](notes/) · [Checks](scripts/)
