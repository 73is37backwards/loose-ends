# loose-ends

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24733863.svg)](https://doi.org/10.5281/zenodo.24733863)
[![CI](https://github.com/73is37backwards/loose-ends/actions/workflows/ci.yml/badge.svg)](https://github.com/73is37backwards/loose-ends/actions/workflows/ci.yml)

Proofs, counterexamples and partial results on open mathematics problems, checked in Lean 4 where possible.

[Explore the website →](https://73is37backwards.github.io/loose-ends/) · [View all results →](RESULTS.md)

The index separates proofs, refutations and partial results. Each problem page states what was established, how it was verified and where to find the proof.

## Verify the results

Install [elan](https://github.com/leanprover/elan), then run from the repository root:

```sh
lake exe cache get
lake build
lake env lean .github/axioms.lean
```

For repository conventions, see [AGENTS.md](AGENTS.md).

## Reference

- [Palomar entries](palomar/) · [Citation](CITATION.cff) · [License](LICENSE)
- [Report a correction](https://github.com/73is37backwards/loose-ends/issues)

## Authorship

I maintain this repository and take responsibility for the results that carry my name: I helped solve them and checked that they are correct. The other results were obtained with AI, and that responsibility does not extend to them. Claims of priority may be wrong; if you know of earlier work, please [tell me](https://github.com/73is37backwards/loose-ends/issues).

Álex Lidón Murcia
