# Maximal GD extensions of progressions

**Source:** [Demirov–Trifonov, Problem 7](https://arxiv.org/abs/2607.09937v1).  
**Status:** Already known; proved again here and checked in Lean, for the arithmetic and geometric families. The perfect powers remain open.

## Statement and result

The arithmetic $V_k$ and geometric $W_k$ families admit explicit maximal GD extensions. In prime modulus the maximal extensions of $V_p$ correspond exactly to inclusion-maximal sum-free multiplicative subgroups of the nonzero residues, with a finite algorithm. The perfect-power family $T_k$ remains open.

## Prior work

Demirov–Trifonov already proved maximality of $V_2,V_3$ (Theorem 5) and noted the reduction to prime moduli after Problem 7. The archived paper credits Alon–Bourgain’s study of sum-free subgroups (GAFA 2014). [TrureTuring #25425](https://github.com/the-omega-institute/trureturing/issues/25425), opened on 1 November 2026, contains a written proof of the same classification at prime moduli and of the explicit extensions of $V_k$ and $W_k$. This page came later, on 22 December; what it adds is the Lean proof.

## Verification and files

Lean checks the residue classification (`maxGD_iff_maximal_residues`) and that the explicit lifts are maximal GD sets containing $V_k$ or $W_k$ (`V_construction`, `W_construction`). That some maximal extension exists is immediate from Zorn's lemma; the explicit description is the result. The algorithm for finding the subgroup is proved in the archived paper and tested by a script.

[Archived paper](https://github.com/73is37backwards/loose-ends/blob/fe60fc6a7b565488b662e4ff084632d71a43ce5a/problems/demirov_trifonov_gd_sets/paper.pdf) · [Lean](lean/) · [Archived technical notes and original checked sources](https://github.com/73is37backwards/loose-ends/tree/9076ae0c418c068df6aed7a87d6968b6651fdea8/problems/demirov_trifonov_gd_sets/notes) · [Checks](scripts/)
