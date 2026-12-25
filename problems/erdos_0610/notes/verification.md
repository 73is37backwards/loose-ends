# Verification record

## Release gate summary

- **Gate 0 (candidate selection): pass** — self-contained unrestricted logarithmic improvement for Erdős #610 using elementary profile counting and finite positive weights, independent of [JMRS21].
- **Gate 1 (exact question, citations and priority): pass** — primary source (Erdős–Gallai–Tuza 1992), Erdős #610 wording, [JMRS21], the April 2026 note, and the Lemma 7 objection (JakeMallen's 26 August 2026 forum post `#post-8594` and I. Melnyk's note on `erdosproblems.ai`) verified; bounded priority screening recorded in [priority.md](priority.md).
- **Gate 2 (mathematics): pass** — full line-by-line independent reconstruction of all lemmas, constants, and edge cases with zero unresolved objections.
- **Gate 3 (formal and computational evidence): pass** — all 13 Lean modules and 4 headline declarations checked with standard axioms only; exhaustive finite checker (`verify_finite_fibers.py`, 1,100 graphs + 3 negative controls) passes.
- **Gate 4 (manuscript and repository): pass** — five-page PDF rebuilt cleanly after edits and visually verified; `AGENTS.md` headings (`\section*{AI disclosure}`), links, and `SHA256SUMS` checked.
- **Gate 5 (release): pending remote CI on final PR head** — exact-head GitHub Actions CI must pass before merge.

## Exact statement and proof

The manuscript proves a lower bound for the maximum size of a vertex set containing no inclusion-maximal clique of size at least two. Its complement intersects every such clique, and conversely every transversal has a safe complement. The Lean definition `CliqueTransversal` uses that literal convention on any finite simple graph. No nontriviality or connectedness hypothesis is imposed. The first #610 assertion is proved with the original strict eventual real quantifier; the stronger order is not claimed.

| Paper claim | Lean declaration |
| :--- | :--- |
| Local weighted partition estimate | `Clique610.local_weight_bound` |
| Finite global estimate | `Clique610.maxSafeCard_parameter_nat` |
| Near-sharp bound for maximum safe set | `Clique610.erdos610_sqrt_log_bound` |
| Near-sharp bound for actual transversal | `Clique610.erdos610_transversal_sqrt_log_bound` |
| Exact literal threshold $n\geq 2^{65536}$ | `Clique610.erdos610_transversal_explicit` |
| First assertion, uniform eventual strict inequality | `Clique610.erdos610_first_question` |

The local module formalizes the hereditary families, maximal clique profiles, weighted subset sums and the two occupancy cases. The global module identifies the exact exterior fibers, then sums conditional bounds and double counts edges. The arithmetic module supplies the explicit constants and uniform divergence independently of any external graph theorem.

## Pinned toolchain and reproducibility

Lean 4.36.0, mathlib revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The final repository-layout build and a fresh dependency-closed compilation of all 13 modules succeeded with warnings treated as errors for the cold check. An independent complete axiom scan of all 244 declarations owned by those modules found only `propext`, `Classical.choice`, and `Quot.sound`. All headline declarations were checked; no extra mathematical assumptions or axioms, `sorry`, `admit`, or `native_decide` is used. Remote CI is a separate gate on the exact PR head.

From the repository root:

```sh
lake build problems.erdos_0610.lean.main
lake env python3 problems/erdos_0610/scripts/check.py
lake env lean problems/erdos_0610/scripts/audit.lean
python3 problems/erdos_0610/scripts/verify_finite_fibers.py
```

The exhaustive finite checker uses exact rational arithmetic and has three mutation-detecting negative controls. See [finite checks](finite-checks.md) for exact counts and scope.

## Independent review and manuscript

Two independent mathematical reviewers reconstructed the proof, checked the exact original question and the distinction from the stronger earlier claim, investigated the reported reconstruction gap, verified all constants and checked the Lean theorem interfaces. The final five-page manuscript was built twice and all pages were visually inspected independently, without clipping, missing expressions, or unresolved references. TeX SHA-256 `2d7bf15fc22a1fe8044ce4a4b44e3fc05d23e3a522fdcb8930b63b46484da830`; PDF SHA-256 `197d03e2f20dc3b3c7131d7615b506b82d2c8d916ff99c5c384a736ee0278864`. These checks are independent AI review, not a human referee report.
