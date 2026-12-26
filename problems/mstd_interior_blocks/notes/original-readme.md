# Standalone verification notes

These notes describe the originally checked standalone package. For the integrated proof, use `lake build` at repository root; the current script paths are linked from the problem README. Archived paper: [paper.pdf](https://github.com/73is37backwards/loose-ends/blob/fe60fc6a7b565488b662e4ff084632d71a43ce5a/problems/mstd_interior_blocks/paper.pdf).

# Repeating blocks in sum-dominant sets

For Chu–Luntzlara–Miller–Shao, Integers 20A (2020), Article A5, Section 6:

- Q1: the gain per gap can exceed 1.2 and is unbounded (initial gain and eventual gain). The exact set of possible rational ratios is not classified.
- Q2: an interior block of just one gap can have a positive initial increment. In contrast, the eventual defect is constant for any qualifying block of one or two gaps, and more generally for a symmetric period residue pattern.
- Q4: the eventual cardinalities of the sumset and difference set are affine; the sign of the eventual defect gives a complete, computable criterion for an interior block.

The separate Conjecture 1.3 was refuted by Kumar–Mohan–Pandey (2024); no claim is made for it or the remaining questions.

The paper gives the human proof. The 11 Lean modules prove the cardinality calculations and arbitrary gain, the explicit one-gap counterexample, the eventual-affine criterion on the finite repeated sets and the symmetric/short block result. Main statements: `MSTDInterior.unbounded_layer_growth`, `MSTDInterior.eventual_defect`, `MSTDInterior.first_defect`, `MSTDInterior.second_defect`, `InteriorBlocks.interior_block_criterion`, `InteriorBlocks.short_interior_eventually_constant`. All use only standard axioms. The code defines a repeated set by its fixed fringes and period, which corresponds directly to the chosen block of the consecutive-gap sequence as explained in the paper.

To reproduce, install the pinned Lean toolchain using `elan`, then run `bash proof/verify.sh` in a network-enabled environment. Run `python verification/criterion.py` for an explicit integer algorithm for the eventual coefficients and 600 exact finite checks. Independent audits of the results included separate checks of 2,000 random patterns and direct counts of the example for k through 300; neither experiment is used as proof.
