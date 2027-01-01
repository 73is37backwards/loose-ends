# Repeating interior blocks in sum-dominant sets

**Source:** [Chu–Luntzlara–Miller–Shao, §6](https://math.colgate.edu/~integers/uproc5/uproc5.pdf).\
**Status:** Partial; questions 1, 2 and 4 addressed in the stated scopes.

## Statement and result

Question 1: the gain per gap is unbounded, in particular exceeding 1.2; exact rational ratios are not classified. Question 2: one gap may yield positive initial gain, but the defect $|A+A|-|A-A|$ is eventually constant for every interior block that has at most two gaps, or whose elements, taken modulo the sum of its gaps, form a symmetric set (invariant under some $x\mapsto c-x$). Question 4: an exact criterion, computable from eventually affine cardinalities, for whether a given block is interior; the sets that have an interior block are not described structurally.

## Prior work

Growth under block repetition goes back to [Spohn (1971)](https://doi.org/10.4153/CMB-1971-085-4), and the base-expansion product used for the unbounded gain is classical; see [Hegarty (2007)](https://doi.org/10.4064/aa130-1-4). Conjecture 1.3 of the source, on a specific family of gap sequences, was refuted by [Kumar, Mohan and Pandey (2024)](https://doi.org/10.5281/zenodo.10821719); it is not addressed here. A literature screen located no matching earlier result within this scope; priority is not guaranteed.

## Verification and files

Lean checks the identities, the examples, the existence of the affine formulas, the criterion, and the eventual slopes as explicit cell counts. Computability of the intercepts is proved in the archived paper and implemented in Python.

[Archived paper](https://github.com/73is37backwards/loose-ends/blob/fe60fc6a7b565488b662e4ff084632d71a43ce5a/problems/mstd_interior_blocks/paper.pdf) · [Lean](lean/) · [Archived technical notes and original checked sources](https://github.com/73is37backwards/loose-ends/tree/9076ae0c418c068df6aed7a87d6968b6651fdea8/problems/mstd_interior_blocks/notes) · [Checks](scripts/)
