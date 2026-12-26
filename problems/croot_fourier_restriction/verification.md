# Verification

## Statement and source fidelity

E. S. Croot III and V. F. Lev, *Open problems in additive combinatorics*, CRM Proc. Lecture Notes 43 (2007), 207–233, [DOI](https://doi.org/10.1090/crmp/043/10), [author's preprint, p. 24, Problem 7.7](https://ecroot.math.gatech.edu/E2S-01-11.pdf#page=24). The primary statement was inspected directly. Its Fourier transform is the unnormalised positive-sign transform; $f,g,h,h_0$ all take values in $[0,1]$; $h\le f$, $h_0\le g$. The hypotheses require equal input mass and a strict bound on the input error at nonzero frequencies. There is no equality-of-mass requirement on $h_0$, and none is imposed here.

The counterexample takes $\varepsilon=1/2$, $A=1$, $B=5$, for every integer modulus above an explicit threshold. It applies in particular to every sufficiently large prime, since the finite interval of representatives $`\{0,\ldots,p-1\}`$ is exactly the underlying set of $\mathbb F_p$ and the characters are $e(ax/p)$. The theorem strengthens the input condition to include zero frequency and the three constructed functions are indicators. It tests arbitrary real competitors bounded between zero and $g$.

The signed binary digit sequence and its classical exponential-sum savings are credited to A. O. Gelfond, *Acta Arithmetica* 13 (1968), 259–265, [DOI](https://doi.org/10.4064/aa-13-3-259-265). The simple estimate required here is proved directly. For context, the dense model theorem exposition of Reingold, Trevisan, Tulsiani and Vadhan ([arXiv:0806.0381](https://arxiv.org/abs/0806.0381)) involves different quantitative hypotheses. Neither reference is used as an unproved mathematical assumption.

## Mathematical proof and formal scope

The proof constructs a binary block of size $Q=2^{2m}$ with $m$ odd and $Q\le p<16Q$. The parity polynomial gives an input Fourier bound $Q(7/8)^m$. Complementing the bits proves the mass assertions. The majority-score pairing has the exact signed sum $2\binom{2m-2}{m-1}$, by summing first over two bits. This is at least $Q/[2(2m-1)]$, and bounds every competitor's pairing from below. The score is a sum of square waves whose Wiener norm is bounded by $32(2m)(1+\log p)^2$ via truncated exponentials. Fourier inversion converts this into the required lower bound on a nonzero Fourier error; the score's zero frequency vanishes exactly. The parameter estimates are verified for $p\ge2^{2^{20}}$.

All twelve Lean modules were checked with the pinned Lean 4.36 and Mathlib v4.36.0, using repository-qualified public modules (`module`, `public import`, `@[expose] public section`) and `-DwarningAsError=true`. The top-level theorem `CrootRestriction.counterexample` in [Main.lean](lean/Main.lean) is unconditional apart from the stated integer threshold, with no external theorem argument and no custom axiom. Its inspected dependencies are exactly `propext`, `Classical.choice`, and `Quot.sound`. The local argument in the reusable assembly lemma `counterexample_of_score_wiener` is discharged by the independently compiled theorem `score_wiener`.

Independent mathematical review examined the original problem, strict inequalities, signs and Fourier normalization, binary enumeration, competitor quantifier, central binomial lower bound, grid spacing, harmonic sums, and final parameter inequalities. The final endpoint was separately inspected against the human theorem. No discrepancy was found.

## Reproduction and tests

Run the repository build and axiom audit, then:

~~~sh
python3 problems/croot_fourier_restriction/scripts/check.py
~~~

The standard-library-only checker independently enumerates 279,620 exact binary vectors for $m=1,3,5,7,9$; checks the masses and signed majority identity, using the extremal indicator competitor; and compares discrete Fourier transforms with the product and square-wave expansions, off-grid estimates, Wiener bounds and the Parseval pairing for $p=5,17,61,67,127,257,1031$. Two negative controls (negative-majority support and omitted Fourier normalization) are rejected. The integer counts are exact; the discrete Fourier diagnostics use floating-point arithmetic with tolerance. The numerical tests also include a seeded fractional competitor for each tested modulus. They are bounded diagnostics, not substitutes for Lean's universal result or a numerical test at the enormous proved threshold.

## Priority screen

Search performed on 22 December 2026 using the exact source title, problem number, DOI, author, Fourier spectrum restricted to subsets, Fourier partner functions, dense model theorem, Thue–Morse parity and quantitative counterexample terminology. No matching earlier resolution was located. Related articles include the cited dense model theorem exposition and earlier exponential-sum estimates; these do not supply the stated prime cyclic Fourier partner counterexample.

- ProofXiv direct paper-search queries for `Fourier spectrum of functions restricted to subsets`, `Croot Fourier restriction`, `Croot Lev 7.7` and `Croot` each returned HTTP 200 and zero matches.
- Left to Solve's full public solved API returned HTTP 200 (31,116,933 bytes); exact title, DOI, Fourier spectrum, Croot Fourier, and partner function had no hits. The 16 broad Croot occurrences were inspected and all belonged to Erdős 308 variants and their steps, not this problem.
- Palomar's direct queries returned HTTP 200 with no exact indexed match; its dynamic search coverage was not independently established. Indexed searches on Is It Solved, Papex, and other mathematical result archives returned no matching problem resolution. The analytic restriction-to-sphere problem is unrelated.
- Global all-state GitHub PR queries for the exact problem title and DOI returned none. Broader `Croot "7.7" Fourier` and `Croot Fourier restriction` returned unrelated results, including Erdős 142 and reciprocal Roth bounds. Fork-inclusive repository queries with the exact title and the two broader terms returned no repositories. The current repository's results and existing PRs were also checked; Problem 7.8 is distinct.

A 26 December follow-up found [a second proof](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/fc2798fcda4a6699d6183de24ca9ae295fe6b175/results/number-theory-and-additive/s0246-croot-lev-fourier-subfunction/PROOF.md) of the same refutation. Its 22 December commit is timed 15:43:05 UTC; [this proof](https://github.com/73is37backwards/loose-ends/commit/e41638ef47246446537573dbbe25c6112833b16f) is timed 14:02:32 UTC. With Fourier coefficients divided by the modulus, the other proof gives separation at least $c(\log p)^{-3/4}/\log\log p$ for sufficiently large primes, with disjoint sets of size $(p-1)/2$ and a witness of at least one quarter of the first set. Our theorem gives separation greater than $(\log p)^{-5}$ for every integer modulus above the explicit threshold, with a witness of exactly half the first set. Neither timestamp establishes absolute priority.
