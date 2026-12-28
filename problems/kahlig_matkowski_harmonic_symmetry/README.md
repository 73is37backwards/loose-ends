# Symmetry of the generalized harmonic mean

**Source:** [Kahlig–Matkowski (2020), Problem 1, p. 118](https://doi.org/10.2478/amsil-2020-0015).  
**Status:** Already known; proved again here and checked in Lean. Refuted: an explicit symmetric strict mean satisfies the original hypotheses but differs from the classical means.

## Statement and result

The authors ask whether their generalized harmonic mean can be symmetric only when it and both generating means coincide with the classical harmonic, arithmetic and geometric means. On $(1/3,1/2)$, take $f(x)=1+(\log x-x)/2$ and $g(x)=xe^{-x}$. The generalized mean satisfies $g(H_{f,g}(x,y))=\sqrt{g(x)g(y)}$, so it is symmetric. All three proposed equalities fail whenever $x\ne y$.

## Prior work

The original paper proves restricted symmetry results for linear $f$ or power $g$ (Propositions 3 and 4). The example here has neither restriction. [Kravatskiy (23 December 2026)](https://github.com/alexlegeartis/MathNotSlop/blob/57184794f7f34b836aeafb31af19075325f27b6b/results/analysis-and-dynamical-systems/kahlig-matkowski-nonclassical-symmetric-harmonic-mean/note.tex) published it some hours earlier, with the same two functions on the larger interval $(1/3,1)$. What this page adds is the Lean proof. Later work on the separate generalized mean $H_f=xy/A_f$ by [Głazowska–Matkowski (2022)](https://doi.org/10.1007/s00025-022-01608-5) and [(2025)](https://doi.org/10.1007/s00010-025-01220-2) does not settle the question with $g$ free.

## Verification and files

- [Archived paper](https://github.com/73is37backwards/loose-ends/blob/fe60fc6a7b565488b662e4ff084632d71a43ce5a/problems/kahlig_matkowski_harmonic_symmetry/paper.pdf)
- [Lean proof](lean/main.lean) — all hypotheses, symmetry, strict mean property, and three classical inequalities.
- [Independent checks](scripts/verify.py) · [Archived verification record](https://github.com/73is37backwards/loose-ends/blob/9076ae0c418c068df6aed7a87d6968b6651fdea8/problems/kahlig_matkowski_harmonic_symmetry/verification.md).
