# Verification record

## Scope and priority

- [Erdős–Tenenbaum (1983)](https://doi.org/10.24033/bsmf.1981), Theorem 1, p. 126, establishes existence of a limiting law for bounded functions of consecutive divisor ratios. The discussion on p. 127 establishes continuity at zero for positive powers; Proposition 1, pp. 135–138, supplies the stopped smooth-part approximation.
- [Erdős (1982), §6, pp. 66–67](https://users.renyi.hu/~p_erdos/1982-33.pdf) defines the same statistic at r=1 and announces continuity established at a July 1981 meeting. [Erdős (1985), p. 63](https://old.renyi.hu/~p_erdos/1985-33.pdf) describes the continuity as unproved; the latter paper is proceedings of a 1982 meeting, so publication dates alone cannot resolve the apparent discrepancy. No priority claim is made for r=1. The proof here treats all positive real exponents.
- The other external input is the Hall–Tenenbaum lower-tail upper bound (1988, §4.6), reported by [Tenenbaum (2013), p. 7, equation (15)](https://tenenb.perso.math.cnrs.fr/PPP/Erdos-100.pdf); [Uyar's 2026 accepted upper-bound proof](https://github.com/lefttosolve2/open-math-agents/pull/66392) explicitly uses the left-closed bin convention. The strict-count bound implies the stated non-strict bound by replacing small u by 2u and using the trivial bound for larger u.
- Searches of the original works, subsequent survey and handbook discussions, recent papers, public registries and formalization sources located no complete all-positive-power proof. This is a bounded search, not an absolute priority guarantee; the historical announcement is disclosed.

## Mathematical review

The proof was independently reconstructed by two reviewers: the exact consecutive-divisor envelope identity including n=1, monotonicity of averaged envelope increments, uniform contraction for an absent prime, literal stopped divisor property and deterministic smooth-cutoff sandwich, finite CRT law, small-ratio positivity, marked prime activation, finite-bit antichain averaging, and the reflected limiting CDF. The reviewers verified the two historical statements and the precise 1983 input. The final reference to Uyar explicitly resolves the dyadic endpoint convention for the small-ratio premise. No unresolved mathematical objection remains.

## Formal verification

[Main.lean](lean/Main.lean), theorem `GapRatio.erdos_powered_divisor_ratio_continuity`, quantifies over each real r>0, gives a continuous monotone CDF with limits zero and one and the arithmetic level-count limit for every real threshold with real cutoff. The statistic `meanDivisorRatio` sums successive ratios over the sorted positive-divisor finset with exactly the paper's normalization.

The two external premises are the previously published ET1983 stopped smooth-part approximation `StoppedApprox (meanDivisorRatio r)` and the Hall–Tenenbaum bound `SmallRatioBound upperDyadicRatio`. The latter is verified in the left-closed convention by the cited Uyar work. Unlike the companion dyadic continuity result, this proof does not assume Uyar's smooth-part approximation or the quantitative reciprocal Mertens estimate. No new mathematical result is left as a premise.

| Manuscript | Lean |
| :--- | :--- |
| Section 2: exponential envelope, exact identity and contraction | EnvelopeCore, EnvelopeCopies, Def, Identity, Arithmetic |
| Section 3: deterministic smooth approximation and product-law identification | SmoothTransfer, Crosswalk |
| Section 4: dyadic comparison and absence of zero atom | EnvelopeLower, PositiveLaw |
| Section 5: finite-modification strictness, no atoms and reflected CDF | ModelEndpoint, Main; companion's validated FairAtom, ActivationDivergence and CDFEndpoint |

All 11 new repository-qualified modules compile under Lean 4.36 with warnings treated as errors. The audited declarations use only standard Lean axioms (propext, Classical.choice, Quot.sound).

## Independent finite checks

Run `python3 scripts/check.py`. Exact rational checks cover 600 identities, 3,000 prime multiplication monotonicity comparisons and 2,244 absent-prime contractions for integer powers. A separate numerical diagnostic checks 900 positive noninteger-power contractions. An intentionally strengthened false contraction is rejected. All checks passed; these are supplementary diagnostics.

## Manuscript and release gates

The exact TeX was compiled twice with Tectonic, all five pages visually inspected, references and links checked and no unresolved warnings found.

- Exact question and priority: PASS, with historical ambiguity explicitly recorded.
- Mathematical challenge and literal crosswalk: PASS, independent reconstruction.
- Formal and computational evidence: PASS locally; external results precisely identified, no proof holes or custom axioms.
- Manuscript and repository: PASS.
- Release: pass. Repository-wide build and axiom audit passed on main commit [679ba29](https://github.com/73is37backwards/loose-ends/commit/679ba294a4f650b8e1d6599c70c024109874dbdb), [CI run 51320644930](https://github.com/73is37backwards/loose-ends/actions/runs/51320644930): 455/455 requested declarations used only standard axioms.

## Quantitative upper-end tail extension

Section 6 is a corollary of the companion matching linear bounds for dyadic divisor occupancy, not a separately claimed historical conjecture or priority result. For each fixed positive power, the finite deficit is bounded above and below by positive multiples of phase-mean occupancy. The exact comparison persists in the shared geometric-prime model and yields matching linear upper-end arithmetic tails. The lower comparison was already proved in EnvelopeLower; the upper is an elementary finite-gap inequality.

The literal threshold and real-cutoff natural density appear in `GapRatio.powered_ratio_upperTail_linear` (TailMain), with the original stopped approximation, left-closed dyadic lower-tail bound and the published quantitative reciprocal Mertens estimate (MertensRecipQuant), as in the companion matching-tail paper. The four added modules EnvelopeUpper, TailTransfer, TailArithmetic and TailMain implement the comparison, distribution sandwich and reflected arithmetic endpoint. The original paper's other scopes and priority caveats are unchanged.

The analytical argument and literal Lean statement were reconstructed independently; the added finite comparisons were tested on 1,050 divisor lists and positive real-power choices, with a false strengthened upper bound rejected. The complete revised six-page PDF was built twice and visually inspected. All four added qualified modules and their repository dependencies were recompiled under Lean 4.36 with warnings treated as errors. The three audited new declarations use only the standard axioms. Release remains subject to exact-head CI and merge verification.
