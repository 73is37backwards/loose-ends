# Irreducible decomposition lengths with high special gaps

**Source:** [García-Sánchez–O’Neill, Conjecture 1.1](https://arxiv.org/abs/2602.00404v1); [original 2024 question](https://arxiv.org/abs/2410.13729).  
**Status:** Already known; proved again here and checked in Lean, for one class of semigroups. The full conjecture has been proved by Dong (20 November 2026).

## Statement and result

If every special gap exceeds half the Frobenius number, the possible lengths of irredundant irreducible decompositions form the full interval from the minimum to the number of special gaps. This includes all ordinary numerical semigroups.

## Prior work

The complementary-pair move is due to [Blanco–Rosales](https://arxiv.org/abs/1105.2147). The proof combines a gap-preserving move and cover exchange; it extends the earlier ordinary-family results. [Dong (20 November 2026)](https://doi.org/10.5281/zenodo.24399110) proved [the conjecture for every numerical semigroup](https://github.com/Horace-Maxwell/ai4math-results/blob/v1.24.0/papers/numerical-semigroup-lengths/note.tex) (Theorem 1). Lemma 3 bounds the number of components by the number of special gaps; Remark 2, using the normal form of Lemma 7, gives a decomposition with as many components as there are special gaps above half the Frobenius number. Together these give the exact upper endpoint here. Dong explicitly notes that attainment in Remark 2 is not stated in his Lean files. The result of this page, published on 22 December, is therefore a special case; its Lean proof is separate.

## Verification and files

[Archived paper](https://github.com/73is37backwards/loose-ends/blob/fe60fc6a7b565488b662e4ff084632d71a43ce5a/problems/numerical_semigroup_high_gaps/paper.pdf) · [Lean](lean/) · [Archived technical notes and original checked sources](https://github.com/73is37backwards/loose-ends/tree/9076ae0c418c068df6aed7a87d6968b6651fdea8/problems/numerical_semigroup_high_gaps/notes) · [Checks](scripts/)
