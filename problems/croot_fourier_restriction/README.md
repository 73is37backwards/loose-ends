# Croot's Fourier restriction problem

**Source:** [Croot–Lev (2007), Problem 7.7, p. 24 of the author version](https://ecroot.math.gatech.edu/E2S-01-11.pdf#page=24).

**Status:** Refuted, even for indicators.

## Statement and result

The problem asks whether functions with sufficiently close Fourier spectra necessarily have comparable subfunctions with similarly close spectra. For every integer modulus $p\ge 2^{2^{20}}$, there exist indicators $f,g,h$, with $h\le f$, equal mass for $f,g$ exceeding $p/\log p$, and $h$ of half the mass of $f$, such that

$$\max_a |\widehat f(a)-\widehat g(a)|<p\exp(-\sqrt{\log p}),$$

but every real $0\le h_0\le g$ satisfies

$$\max_{a\ne0}|\widehat h(a)-\widehat h_0(a)|>\frac{p}{(\log p)^5}.$$

This refutes the original prime-modulus question with $\varepsilon=1/2,A=1,B=5$. The counterexample uses binary-digit parity and majority. All steps, including the Fourier and asymptotic estimates, are verified in Lean; no external mathematical premise is assumed.

## Prior work

The source credits Problem 7.7 to Ernie Croot. The input estimate uses Gelfond's classical Thue–Morse exponential-sum bound. On 22 December 2026, [this proof](https://github.com/73is37backwards/loose-ends/commit/e41638ef47246446537573dbbe25c6112833b16f) was committed at 14:02 UTC and [a second proof](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/fc2798fcda4a6699d6183de24ca9ae295fe6b175/results/number-theory-and-additive/s0246-croot-lev-fourier-subfunction/PROOF.md) at 15:43 UTC. The latter gives a larger separation for sufficiently large primes; ours works for every integer modulus above the stated threshold, with exactly half the mass. These dates compare public commits, not the discovery of the proofs.

## Verification and files

- [Archived paper](https://github.com/73is37backwards/loose-ends/blob/fe60fc6a7b565488b662e4ff084632d71a43ce5a/problems/croot_fourier_restriction/paper.pdf)
- [Lean development](lean/Main.lean) · [Archived verification](https://github.com/73is37backwards/loose-ends/blob/9076ae0c418c068df6aed7a87d6968b6651fdea8/problems/croot_fourier_restriction/verification.md) · [Independent checker](scripts/check.py)
- [Original problem](https://ecroot.math.gatech.edu/E2S-01-11.pdf#page=24) · [Published survey](https://doi.org/10.1090/crmp/043/10)

