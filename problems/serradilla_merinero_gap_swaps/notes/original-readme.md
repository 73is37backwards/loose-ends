# Standalone verification notes

These notes describe the originally checked standalone package. For the integrated proof, use `lake build` at repository root; the current script paths are linked from the problem README. Archived paper: [paper.pdf](https://github.com/73is37backwards/loose-ends/blob/fe60fc6a7b565488b662e4ff084632d71a43ce5a/problems/serradilla_merinero_gap_swaps/paper.pdf).

# Successful large-gap swaps and the number of double-gap obstructions

Answers to Serradilla-Merinero, [Question 8.2, arXiv:2612.26281v1](https://arxiv.org/html/2612.26281v1#S8).

- The whole genus-preserving orbit succeeds exactly when the two static conditions in Theorem 1 hold.
- For every fixed k≥3, both the unrestricted count and its natural-domain restriction have sharp order Θ(g^(k−2)). This is a polynomial growth bound, not an exact polynomial formula.

## Included files

- `proof/`: Lean 4.36.0 formalization, Mathlib pinned to fc4f59e577feb1a4956671bc04ac18aaaf8cd842. Run `bash verify.sh` from that directory with elan/Lake installed. In particular, `SwapOrbit.whole_orbit` and `SerradillaMerinero.count_sandwich` express the complete claims.
- `verification/`: independent finite computational checks, supplemental only. The Lean proof and analytic proof do not depend on these checks.

The original paper's Question 8.1 and Question 8.3 are not addressed.
