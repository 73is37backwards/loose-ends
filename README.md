# loose-ends

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24733863.svg)](https://doi.org/10.5281/zenodo.24733863)
[![CI](https://github.com/73is37backwards/loose-ends/actions/workflows/ci.yml/badge.svg)](https://github.com/73is37backwards/loose-ends/actions/workflows/ci.yml)

Proofs, counterexamples and partial results on open problems, checked in Lean 4 with Mathlib where possible.

## Results

**[View all results →](RESULTS.md)**

The index groups proofs, refutations, and partial results into separate tables. Each problem page explains the statement, what was already known, and exactly what the proof establishes.

## Build

Install [elan](https://github.com/leanprover/elan), then run from the repository root:

```bash
lake exe cache get                  # download prebuilt Mathlib
lake build                          # check the Lean proofs
lake env lean .github/axioms.lean   # inspect the main theorems' axioms
```

The theorems listed in [the axiom check](.github/axioms.lean) use only Lean's standard axioms. Build individual papers with `pdflatex paper.tex`. CI checks changed Lean modules and their dependents, and does a clean rebuild weekly.

## Structure

- [Problems](problems/): one folder per result, with its paper, Lean proof and scripts where available.
- [Palomar entries](palomar/): formal challenges and solutions prepared for the registry.
- [Working rules](AGENTS.md) · [Citation](CITATION.cff) · [Corrections and issues](https://github.com/73is37backwards/loose-ends/issues)

## Attribution

If no author is listed, the result was obtained entirely with AI.

Details on AI assistance are in the individual problem records.

## License

[Apache-2.0](LICENSE), the license also used by Mathlib and formal-conjectures.
