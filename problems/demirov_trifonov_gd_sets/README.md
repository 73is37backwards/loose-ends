# Maximal GD extensions of progressions

**Source:** [Demirov–Trifonov, Problem 7](https://arxiv.org/abs/2607.09937v1).  
**Status:** Partial; the arithmetic and geometric families are solved.

## Statement and result

The arithmetic $V_k$ and geometric $W_k$ families admit explicit maximal GD extensions. In prime modulus the maximal extensions of $V_p$ correspond exactly to inclusion-maximal sum-free multiplicative subgroups of the nonzero residues, with a finite algorithm. The perfect-power family $T_k$ remains open.

## Prior work

Demirov–Trifonov already proved maximality of $V_2,V_3$ (Theorem 5) and noted the reduction to prime moduli after Problem 7. The archived paper credits Alon–Bourgain’s study of sum-free subgroups (GAFA 2014); the lifting classification is the result here. A literature screen located no matching earlier result within this scope; priority is not guaranteed.

## Verification and files

Lean checks the residue classification (`maxGD_iff_maximal_residues`) and that the explicit lifts are maximal GD sets containing $V_k$ or $W_k$ (`V_construction`, `W_construction`). That some maximal extension exists is immediate from Zorn's lemma; the explicit description is the result. The algorithm for finding the subgroup is proved in the archived paper and tested by a script.

[Archived paper](https://github.com/73is37backwards/loose-ends/blob/fe60fc6a7b565488b662e4ff084632d71a43ce5a/problems/demirov_trifonov_gd_sets/paper.pdf) · [Lean](lean/) · [Technical notes and original checked sources](notes/) · [Checks](scripts/)
