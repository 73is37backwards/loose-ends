# Standalone verification notes

These notes describe the originally checked standalone package. For the integrated proof, use `lake build` at repository root; the current script paths are linked from the problem README. Archived paper: [paper.pdf](https://github.com/73is37backwards/loose-ends/blob/fe60fc6a7b565488b662e4ff084632d71a43ce5a/problems/numerical_semigroup_high_gaps/paper.pdf).

# Irreducible decomposition lengths of numerical semigroups with high special gaps

Result. If S is a proper numerical semigroup and every special gap exceeds half of its Frobenius number, the set of lengths of irredundant decompositions into irreducible numerical semigroups is the complete integer interval from its minimum to the number of special gaps. In particular, the interval property holds for every ordinary semigroup H_m, m ≥ 2, with upper endpoint floor(m/2).

This settles the high-special-gap subclass of García-Sánchez–O'Neill Conjecture 1.1 (arXiv:2602.00404v1), including the gaps not covered by their prior ordinary-family Theorem 4.3. [Dong’s earlier written proof](https://github.com/Horace-Maxwell/ai4math-results/blob/v1.24.0/papers/numerical-semigroup-lengths/note.tex) establishes the interval property without the high-gap condition (Theorem 1), and its Lemma 3 and Remark 2 imply our endpoint in the high-gap case. This theorem does not give a closed formula for the minimum length.

- `FlipCore.lean`, `CoverCore.lean`, `Bridge.lean`: standalone formal proof. Main declarations `HighGap.exact_interval` and `HighGap.ordinary_exact_interval` use the literal numerical-semigroup, irreducibility, intersection, and irredundancy definitions.
- `verify.sh`: compile the proof using Lean 4.36.0 (set `LEAN` to an executable path if needed); no external dependencies. Only standard logical axioms are used.

The original interval question appeared in García-Sánchez, [arXiv:2410.13729](https://arxiv.org/abs/2410.13729) (2024), later published in *Commun. Korean Math. Soc.* 40 (2025), 587–592, §3. The exact conjecture and earlier partial ordinary case appear in García-Sánchez and O'Neill, [arXiv:2602.00404v1](https://arxiv.org/abs/2602.00404v1), Conjecture 1.1, Theorem 4.3 and Remark 4.4. Blanco and Rosales, [arXiv:1105.2147](https://arxiv.org/abs/1105.2147), Proposition 5 and Corollary 6, established the classical complementary-pair move. The present argument chooses the least element outside the fixed base semigroup and combines this with private-gap cover exchange. The original search missed [Dong’s 20 November 2026 archive](https://doi.org/10.5281/zenodo.24399110); this package is a later formalization of the high-gap case.

- `check.js` and `check.log`: independent exhaustive census (Node.js): 1,651 qualifying semigroups through Frobenius number 19, 12,901 distinct admissible masks, zero violations.
