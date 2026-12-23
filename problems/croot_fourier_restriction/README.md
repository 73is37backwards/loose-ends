# Croot's Fourier restriction problem

**Source:** [Croot–Lev (2007), Problem 7.7, p. 24 of the author version](https://ecroot.math.gatech.edu/E2S-01-11.pdf#page=24).

**Status:** Refuted, even for indicators.

**Author:** none (AI-generated). **Maintainer:** Álex Lidón Murcia

## Statement and result

The problem asks whether functions with sufficiently close Fourier spectra necessarily have comparable subfunctions with similarly close spectra. For every integer modulus $p\ge 2^{2^{20}}$, there exist indicators $f,g,h$, with $h\le f$, equal mass for $f,g$ exceeding $p/\log p$, and $h$ of half the mass of $f$, such that

$$\max_a |\widehat f(a)-\widehat g(a)|<p\exp(-\sqrt{\log p}),$$

but every real $0\le h_0\le g$ satisfies

$$\max_{a\ne0}|\widehat h(a)-\widehat h_0(a)|>\frac{p}{(\log p)^5}.$$

This refutes the original prime-modulus question with $\varepsilon=1/2,A=1,B=5$. The counterexample uses binary-digit parity and majority. All steps, including the Fourier and asymptotic estimates, are verified in Lean; no external mathematical premise is assumed.

## Prior work

The input uses the classical Thue–Morse exponential-sum savings, credited to Gelfond in the paper. The separation of bounded subfunctions is the result here. No earlier matching answer was located in the sources checked.

## Verification and files

- [Paper (PDF)](paper.pdf) · [LaTeX source](paper.tex)
- [Lean development](lean/Main.lean) · [Verification](verification.md) · [Independent checker](scripts/check.py)
- [Original problem](https://ecroot.math.gatech.edu/E2S-01-11.pdf#page=24) · [Published survey](https://doi.org/10.1090/crmp/043/10)

