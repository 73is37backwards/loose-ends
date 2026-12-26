# Uniqueness of extremal circulant rank matrices

**Source:** [Parnas–Shraibman (2025), final question, p. 5](https://arxiv.org/abs/2507.05824v2); journal version [Discrete Applied Mathematics (2026)](https://doi.org/10.1016/j.dam.2026.02.014).  
**Status:** Exact classification for even orders; unique at 4 and 6 (previously proved), nonunique at every even order from 8 and at order 2.

## Statement and result

For even $n$, the authors ask when the half-one, half-zero circulant matrix is the only $n\times n$ zero–one matrix of real rank $1+n/2$ and binary rank, Boolean rank and isolation number all equal to $n$, up to row and column permutations and transposition. A uniform signed block construction supplies a different matrix for every even $n\ge8$. The proof uses a sum/difference change of basis and a local row-intersection invariant. The order-two matrix is nonunique if included, and odd orders cannot have the required real rank.

## Prior work

Parnas and Shraibman proved the uniqueness cases 4 and 6 in Corollaries 19 and 21 and used the circulant matrices to establish the rank gap. The construction here resolves nonuniqueness in all remaining even orders; it does not address the separate problem of the largest binary rank at a fixed real rank.

## Verification and files

- [Archived paper](https://github.com/73is37backwards/loose-ends/blob/fe60fc6a7b565488b662e4ff084632d71a43ce5a/problems/parnas_shraibman_circulant_rank/paper.pdf)
- [Lean proof](lean/) — full counterexample family and order two, exact ranks and inequivalence including transpose. Orders 4 and 6 use the previously published uniqueness results, independently checked by exhaustive exact enumeration.
- [Checks](scripts/) · [Verification record](verification.md).
