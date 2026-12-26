# Standalone verification notes

These notes describe the originally checked standalone package. For the integrated proof, use `lake build` at repository root; the current script paths are linked from the problem README. Archived papers: [paper.pdf](https://github.com/73is37backwards/loose-ends/blob/fe60fc6a7b565488b662e4ff084632d71a43ce5a/problems/sullivan_watling_divisibility/paper.pdf), [extrema.pdf](https://github.com/73is37backwards/loose-ends/blob/fe60fc6a7b565488b662e4ff084632d71a43ce5a/problems/sullivan_watling_divisibility/extrema.pdf).

# Counterexamples to three conjectures on independent divisibility pairs

Sullivan and Watling, *Integers* 13 (2013), Article A65, Conjectures 6.5, 6.6 and 6.10. Original article: https://math.colgate.edu/~integers/n65/n65.pdf.

For uniformly selected integers in `{1,...,N}`, let `v(N)` count ordered pairs `1 < q < s < N` whose two divisibility events are independent. The identity checked in the proofs is `(N/q)*(N/s) = N*(N/lcm(q,s))`, with integer divisions.

- Conjecture 6.5 is false: there are arbitrarily large explicit `N` with `2*v(N) > N`.
- Conjecture 6.6 is false: there are arbitrarily large explicit `N` not divisible by 7 (hence not by 420) with `20*v(N) > 9*N`.
- Conjecture 6.10 is false: the mean of `v(N)/N` converges to the positive series in Theorem 2 of the paper, and its limit is at most `0.143868736128`, strictly less than `0.14387`.

The first two witnesses come from disjoint intervals and exact integer finite sums, rather than evaluating `v(N)` by enumerating the enormous integers. The third uses periodic counting of coprime integers, uniform tails, and an exact rounded upper certificate.

## Files

- `proof/`: Lean 4.36 with pinned Mathlib. The literal finite count and the limiting mean are formalized. `modules.txt` lists sources in dependency order. `DivPairsResults.lean` contains the literal negations of Conjectures 6.5 and 6.6; `AllResults.lean` proves arbitrarily large counterexamples. `MeanComplete.lean` contains `SullivanMean.actual_mean`, the unconditional limiting-average refutation. All final theorems use only `propext`, `Classical.choice`, and `Quot.sound`.
- `verification/`: independent exact Python checkers and Lean verification logs.

Run `bash proof/verify.sh` in a network-enabled environment with `elan` installed. It obtains the pinned Mathlib cache and compiles the ordered modules with warnings treated as errors. For the independent exact arithmetic, run `python verification/check.py` and `python verification/mean_check.py`.
