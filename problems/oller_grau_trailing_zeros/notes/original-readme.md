# Standalone verification notes

These notes describe the originally checked standalone package. For the integrated proof, use `lake build` at repository root; the current script paths are linked from the problem README. Archived paper: [paper.pdf](https://github.com/73is37backwards/loose-ends/blob/fe60fc6a7b565488b662e4ff084632d71a43ce5a/problems/oller_grau_trailing_zeros/paper.pdf).

# Counterexample to a conjecture on trailing zeros of factorials

Oller–Marcén and Grau, *Journal of Integer Sequences* 14 (2011), Article 11.6.8, Conjecture 26; arXiv:1002.4175v1 (22 February 2010), Conjecture 2. Original: https://arxiv.org/abs/1002.4175.

For square-free base `b=2310` and `k=2309`, the exact base-eleven digit sum of `b^k` is 25700. The exact factorial trailing-zero count differs from the principal term by 2570 with ordinary floor, or 2569 with nonterminating digit truncation. Both quantities have two base-2310 digits, while the conjectured upper bound is one.

- `proof/Counterexample.lean`, `proof/Exact.lean`: literal factorial multiplicity, exact finite digit sum, strict counterexample, and exact values under both truncation conventions. All final theorems use only standard Lean axioms.
- `verification/`: independent exact Python calculation and Lean build logs.

Run `bash proof/verify.sh` in a network-enabled setup with `elan` installed, or `python verification/check.py` for the supplementary exact arithmetic.
