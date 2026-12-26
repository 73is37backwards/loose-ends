# Standalone verification notes

These notes describe the originally checked standalone package. For the integrated proof, use `lake build` at repository root; the current script paths are linked from the problem README. Archived papers: [paper.pdf](https://github.com/73is37backwards/loose-ends/blob/fe60fc6a7b565488b662e4ff084632d71a43ce5a/problems/mary_partition_residues/paper.pdf), [binary-paper.pdf](https://github.com/73is37backwards/loose-ends/blob/fe60fc6a7b565488b662e4ff084632d71a43ce5a/problems/mary_partition_residues/binary-paper.pdf).

# Complete coverage of residues for m-ary partitions at prime-supported moduli

Let `b_m(n)` be the literal number of partitions of `n` into powers of an integer base `m >= 3` with unrestricted multiplicities. Let `M > 0` have no prime divisors outside those dividing `m`.

- If `m != 6`, every residue modulo `M` occurs infinitely often.
- If `m = 6` and `12` does not divide `M`, every residue occurs infinitely often.
- If `m = 6` and `12` divides `M`, the only absent residues are the lifts of 7 and 11 modulo 12. Every other residue occurs infinitely often.

In particular every residue modulo every base power occurs infinitely often for bases other than six; at base six the exception is exact. The result gives a negative answer to the first clause of Zindulka's Problem 2 and completes coverage at all supported moduli. It does not classify arbitrary unsupported moduli, base two, or noninteger bases.

## Files

- `proof/`: 80 Lean 4.36 modules with pinned Mathlib. Final theorems `MaryClassification.actual_full_coverage` and `MaryClassification.actual_full_occurs` in `MixedActual.lean`; both use only `propext`, `Classical.choice`, and `Quot.sound`.
- `verification/`: fresh full Lean build log; independent exact finite checks for odd, divisible-by-four, and remaining mixed cases, including all eight commutator matrices. The checks are not used in the proof.

To reproduce, install the pinned Lean toolchain using `elan`, then run `bash proof/verify.sh` in a network-enabled environment. The script obtains the pinned mathlib cache and compiles every module in dependency order with warnings treated as errors.

Run `node verification/odd-audit.js`, `node verification/even-audit.js`, `node verification/mixed-projection-audit.js`, and `node verification/commutator-table-audit.js` for supplementary exact experimental checks. The recorded mixed projection audit enumerated 1,608,059 reachable states across 15 representative cases, including mixed odd primes and powers of two up to exponent six; no discrepancies were found. Earlier digit formulae and zero-residue congruences are credited in the paper.

---

# Complete binary partition residue classification

Let `b(n)` count partitions of a nonnegative integer `n` into powers of two, with repetitions allowed and order ignored.

- Modulo `2^k`, for `k >= 3`, the recurring residues are exactly those congruent to `2`, `4`, or `6` modulo eight. Each occurs infinitely often.
- Modulo four, exactly `0` and `2` recur; modulo two, only `0` recurs.
- For every `k >= 1`, the residue `1` occurs precisely at `n=0,1` and no other nonrecurring residue ever occurs. Modulo one, the unique residue occurs at every argument.

Churchhouse established the classical exclusion in 1969. The contribution of this paper is the full converse, including infinitely many occurrences of every permitted residue at every power of two. It completes the remaining integer-base case of the companion prime-supported residue classification; no claim is made for moduli involving odd primes or noninteger bases.

## Files

- `proof/`: Lean 4.36 with pinned Mathlib. Final theorem `EvenAry.Truncated.MixedSetup.binary_recurring_iff` in `BinaryFinal.lean`, and the exact exceptional occurrences in `BinaryOccurrence.lean`.
- `verification/`: fresh full Lean build log and independently reproduced finite trace using polynomial expansion. The trace checker is not a dependency of the formal proof.

Run `bash proof/verify.sh` in a network-enabled environment with `elan` installed. It obtains the pinned Mathlib cache and compiles every module in dependency order with warnings treated as errors. Run `python verification/trace.py` to reproduce the independent finite calculations.
