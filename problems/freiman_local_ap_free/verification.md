# Verification

References to this result's paper (its sections, lemmas and theorem numbers) are to the archived version: [paper.pdf](https://github.com/73is37backwards/loose-ends/blob/fe60fc6a7b565488b662e4ff084632d71a43ce5a/problems/freiman_local_ap_free/paper.pdf).

Record for the [release gate](../../REVIEW.md).

## 1. Question and priority

**Correction, 26 December 2026.** The search described below missed an earlier result: Ferudun (29 September 2026) had already proved the finite characterization and the values up to 8. The [problem page](README.md#prior-work) gives the reference and says what is left as new.

The literal question is in Croot–Lev (2007), §3.5, p. 12 of the [author version](https://ecroot.math.gatech.edu/E2S-01-11.pdf), published pp. 207–233 ([DOI](https://doi.org/10.1090/crmp/043/10)). It concerns strictly increasing sequences of nonnegative integers with no three-term progression among any window of s consecutive terms. The source gives general estimates and periodic examples at s=4 and s=8. Our result gives a finite exact optimization problem, rationality and periodic attainment for every s≥3, and evaluates the first six window lengths. No closed elementary expression in s is claimed. Searches on the literal wording, equivalent phrases and the named problem in primary literature, ProofXiv, Palomar, Left to Solve and GitHub found no equivalent result. This is not absolute priority assurance.

## 2. Mathematics: pass

An independent reviewer reconstructed the compression, finite graph, finite-cycle optimum, conversion of gap length into upper density, and explicit certificates for s=3–8. The reviewer confirmed the original source's examples, and independently recomputed the 40 admissible small tuples, minimum slacks and all cyclic windows. The manuscript now states the equivalent minimum over nonempty closed directed walks of length at most V and explains its equality with the simple-cycle minimum, matching what Lean uses.

## 3. Formal and computational evidence: pass

| Manuscript | Lean |
| :--- | :--- |
| Compression of gap sequences | Compression |
| Finite walk decomposition and attainment | Graph |
| Literal overlap graph and exact edge weights | GraphBridge |
| Literal AP-free sequence, periodicity and finite-count inequalities | Density |
| Finite potential and small exact optimal gaps | Potential, Small |
| Literal small exact density inequalities | SmallDensity |

The finite-cutoff theorem `freiman_local_density` uses the nonnegative integer count, rational optimum and periodic attainment. Dividing its bounds by X+1 proves the density conclusion. The closed-walk minimum follows from the periodic optimizer and the uniform bound on every walk by applying it to repeated copies of any competing closed walk. The small exact bounds are checked in `density34_exact` and `density58_exact`.

All seven exact repository-qualified modules were freshly compiled with Lean 4.36 and `warningAsError=true`. The printed declarations, including all three headline theorems, depend only on standard axioms (propext, Classical.choice, Quot.sound) or fewer. No external mathematical premises, proof holes, or custom axioms are used.

Supplementary exact Python diagnostics: `python3 scripts/check.py` checks the potential over 40 valid small tuples, compression over 560 inputs and 6,083 replacements, and 13,999 prefix bounds; next-length mutations are rejected. All passed.

## 4. Repository build: pass

Repository-wide build and axiom audit passed on main commit [679ba29](https://github.com/73is37backwards/loose-ends/commit/679ba294a4f650b8e1d6599c70c024109874dbdb), [CI run 51320644930](https://github.com/73is37backwards/loose-ends/actions/runs/51320644930): 455/455 requested declarations used only standard axioms.
