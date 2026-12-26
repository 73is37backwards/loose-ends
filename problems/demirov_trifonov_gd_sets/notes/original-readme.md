# Standalone verification notes

These notes describe the originally checked standalone package. For the integrated proof, use `lake build` at repository root; the current script paths are linked from the problem README. Archived paper: [paper.pdf](https://github.com/73is37backwards/loose-ends/blob/fe60fc6a7b565488b662e4ff084632d71a43ce5a/problems/demirov_trifonov_gd_sets/paper.pdf).

# Maximal GD sets containing arithmetic and geometric progressions

Demirov–Trifonov, arXiv:2607.09937v1, Problem 7: constructive solutions for the complete arithmetic and geometric families `V_k` and `W_k`. For every prime `p`, all maximal GD extensions of `V_p` are exactly the inverse images of inclusion-maximal sum-free multiplicative subgroups of the nonzero residues modulo `p`. The perfect-power family `T_k` is not resolved.

- `proof/GDExt.lean`: literal definitions of the integer sets, full maximality and classification results, and finite maximum-cardinality certificate.
- `verification/`: fresh Lean log and finite algorithm with independent subgroup check for every prime below 200.

Main Lean theorems: `GDExt.prime_solution`, `GDExt.maxGD_eq_lift_image`, `GDExt.maxGD_image_max`, `GDExt.V_solution`, `GDExt.W_solution`, `GDExt.max_card_lift`. Only standard axioms used.

Install pinned Lean with `elan` and run `bash proof/verify.sh` in a network-enabled environment. Run `python verification/check.py` for the supplemental finite checks.
