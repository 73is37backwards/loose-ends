# loose-ends

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24733863.svg)](https://doi.org/10.5281/zenodo.24733863)
[![CI](https://github.com/73is37backwards/loose-ends/actions/workflows/ci.yml/badge.svg)](https://github.com/73is37backwards/loose-ends/actions/workflows/ci.yml)

Proofs, counterexamples and partial results on open problems, checked in Lean 4 with Mathlib where possible.

## Attribution

If no author is listed, the result was obtained entirely with AI.

## Results

| | Problem&nbsp;&nbsp;&nbsp;&nbsp;&nbsp;&nbsp;&nbsp;&nbsp;&nbsp;&nbsp;&nbsp;&nbsp;&nbsp;&nbsp;&nbsp; | Result&nbsp;&nbsp;&nbsp;&nbsp;&nbsp;&nbsp;&nbsp;&nbsp;&nbsp;&nbsp;&nbsp;&nbsp;&nbsp;&nbsp;&nbsp;&nbsp;&nbsp;&nbsp;&nbsp;&nbsp;&nbsp;&nbsp;&nbsp;&nbsp;&nbsp;&nbsp;&nbsp;&nbsp;&nbsp;&nbsp;&nbsp;&nbsp;&nbsp;&nbsp;&nbsp;&nbsp;&nbsp;&nbsp;&nbsp;&nbsp;&nbsp;&nbsp;&nbsp;&nbsp;&nbsp;&nbsp;&nbsp;&nbsp;&nbsp;&nbsp;&nbsp;&nbsp;&nbsp;&nbsp;&nbsp;&nbsp;&nbsp;&nbsp;&nbsp;&nbsp; | Files |
|:-:|---|---|:-:|
| ✅ | [Rivera's kth-roots conjecture](problems/rivera_kth_roots) | True for every k. Also proved independently by A. Curtis | [📄](problems/rivera_kth_roots/paper.pdf)&nbsp;[🔷](problems/rivera_kth_roots/lean)&nbsp;[🧪](problems/rivera_kth_roots/scripts) |
| ✅ | [Double occurrence words of index two](problems/dow_recurrence_index) | True: the count of index-2 words is 7n³/3 − 6n² − 7n/3 + 10. Also a formula for index 3 | [📄](problems/dow_recurrence_index/paper.pdf)&nbsp;[🔷](problems/dow_recurrence_index/lean)&nbsp;[🧪](problems/dow_recurrence_index/scripts) |
| ❌ | [TxGraffiti Conjecture 3](problems/txgraffiti_0003) | False in every degree divisible by 3 | [🔷](problems/txgraffiti_0003/lean)&nbsp;[🧪](problems/txgraffiti_0003/scripts) |
| 📝 | [Erdős #176](problems/erdos_0176) | Proportional case resolved negatively in the [Davis collection](https://itsdavis.com/solved-conjectures/results/erdos-176-proportional/paired-scales/); our quadratic Gram bounds at smaller thresholds are separate | [📄](problems/erdos_0176/paper.pdf)&nbsp;[🧪](problems/erdos_0176/scripts) |
| ✅ | [O’Neill–Spiro: convex geometric matching saturation](problems/oneill_spiro_matching) | Conjecture 1: the proposed family is the unique minimum up to rotation for r ≥ 3 and n ≥ 2r⁵ | [📄](problems/oneill_spiro_matching/paper.pdf)&nbsp;[🔷](problems/oneill_spiro_matching/lean/main.lean) |
| ✅ | [Ivan–Jaffe: fork plus an isolated point](problems/ivan_jaffe_fork_isolate) | Exact induced saturation number $n+2$ for every $n\ge2$ | [📄](problems/ivan_jaffe_fork_isolate/paper.pdf)&nbsp;[🔷](problems/ivan_jaffe_fork_isolate/lean) |
| ❌ | [O’Neill–Spiro Question 1](problems/oneill_spiro_diagonal) | Neither shared-chord pattern has saturation number asymptotic to $n^2/6$ | [📄](problems/oneill_spiro_diagonal/paper.pdf)&nbsp;[🔷](problems/oneill_spiro_diagonal/lean) |
| ✅ | [Bošković–Keszegh Question 4.1](problems/boskovic_keszegh_oriented_saturation) | A universal upper bound with a deficit of more than $n\lfloor\sqrt n\rfloor$ for every fixed oriented pattern with an arc | [📄](problems/boskovic_keszegh_oriented_saturation/paper.pdf)&nbsp;[🔷](problems/boskovic_keszegh_oriented_saturation/lean) |
| ✅ | [Nearly-Ramsey triangles](problems/dfpp_nearly_ramsey_triangles) | Conjecture 4.1: exactly four isolated shapes and the family with a diameter | [📄](problems/dfpp_nearly_ramsey_triangles/paper.pdf)&nbsp;[🔷](problems/dfpp_nearly_ramsey_triangles/lean)&nbsp;[🧪](problems/dfpp_nearly_ramsey_triangles/scripts) |
| ❌ | [O’Neill–Spiro: convex geometric S₃ saturation](problems/oneill_spiro_s3) | Conjecture 2 is false: the saturation number has linear order | [📄](problems/oneill_spiro_s3/paper.pdf)&nbsp;[🔷](problems/oneill_spiro_s3/lean/main.lean)&nbsp;[🧪](problems/oneill_spiro_s3/scripts/verify.py) |
| ✅ | [Bošković–Keszegh: edge-ordered diamond saturation](problems/edge_ordered_diamond_d0) | All four minimum/every-insertion saturation and semisaturation functions are asymptotic to n log n / log log n | [📄](problems/edge_ordered_diamond_d0/paper.pdf)&nbsp;[🔷](problems/edge_ordered_diamond_d0/lean/main.lean) |
| ✅ | [Bošković–Keszegh: the six central-minimum diamonds](problems/edge_ordered_diamond_family) | Complete growth classification; three exact 2n−3 minimum-insertion counts | [📄](problems/edge_ordered_diamond_family/paper.pdf)&nbsp;[🔷](problems/edge_ordered_diamond_family/lean/main.lean) |
| ❌ | [Damásdi–Dong–Scheucher–Zeng: transitive path saturation](problems/ddzs_transitive_saturation) | Problem 24: strict separation from the maximum avoiding order for all path orders k, ℓ ≥ 5 | [📄](problems/ddzs_transitive_saturation/paper.pdf)&nbsp;[🔷](problems/ddzs_transitive_saturation/lean/main.lean)&nbsp;[🧪](problems/ddzs_transitive_saturation/scripts) |
| 🧩 | [Erdős #727](problems/erdos_0727) | The cases k = 2 and k = 3 | [📄](problems/erdos_0727/paper.pdf)&nbsp;[🔷](problems/erdos_0727/lean)&nbsp;[🧪](problems/erdos_0727/scripts) |
| 🧩 | [Erdős #835](problems/erdos_0835) | Exponential gap for partial colorings (paper), signed gap and two-point reduction (Lean). First open k = 16 | [Gap](problems/erdos_0835/stability.pdf) · [Repair](problems/erdos_0835/repair.pdf) · [Symmetries](problems/erdos_0835/symmetries.pdf) · [📄](problems/erdos_0835/paper.pdf) · [🔷](problems/erdos_0835/lean) · [🧪](problems/erdos_0835/scripts) |
| ✅ | [Recursive-line Zarankiewicz number at 14 by 4](problems/zarankiewicz_rl_14x4) | Exact value 37; stabilization starts at 15 rows | [📄](problems/zarankiewicz_rl_14x4/paper.pdf)&nbsp;[🔷](problems/zarankiewicz_rl_14x4/lean/main.lean)&nbsp;[🧪](problems/zarankiewicz_rl_14x4/scripts) |
| 📝 | [Xu–He–Lu: bipartite even-cycle saturation](problems/xu_he_lu_cycle_saturation) | Conjecture 6.2 false for all parameters; optimal linear worst-host excess and logarithmic large-host excess | [📄](problems/xu_he_lu_cycle_saturation/paper.pdf) · [Ring](problems/xu_he_lu_cycle_saturation/ring.pdf) · [🧪](problems/xu_he_lu_cycle_saturation/scripts) |

| Icon | Meaning |
|:-:|---|
| ✅ | **Proved**: the statement is true, and the proof is checked in Lean |
| 📝 | **Proved on paper**: a written proof with computer checks, not yet in Lean |
| ❌ | **Disproved**: a counterexample, checked in Lean |
| 🧩 | **Partial**: a checked result that does not settle the whole problem |
| 🚧 | **Work in progress**: a proof sketch or unfinished write-up, recorded in its current state |
| 📄 | Paper |
| 🔷 | Lean proof |
| 🧪 | Computations: searches and numerical checks |

Each problem folder has a README with the statement, the result, what was known before and what each file contains.

AI assistance is described in the individual problem records. The theorems in [`.github/axioms.lean`](.github/axioms.lean) use only Lean's standard axioms. Corrections are welcome in the [issues](https://github.com/73is37backwards/loose-ends/issues).

## Structure

```
problems/               one folder per problem
└── <problem>/
    ├── README.md       statement, result, prior work, file guide
    ├── paper.tex       write-up, built into paper.pdf
    ├── lean/           formal proof
    └── scripts/        searches and numerical checks
palomar/                entries for the Palomar registry of Lean-verified results
.github/
├── axioms.lean         the main theorems, whose axioms CI checks
├── dependabot.yml      keeps the pinned CI actions up to date
└── workflows/ci.yml    builds the Lean files that changed, and their dependents
lakefile.toml           Lean project, with Mathlib as dependency
CITATION.cff            how to cite this repository
AGENTS.md               working rules for contributors and AI agents
```

## Build

You need [elan](https://github.com/leanprover/elan).

```bash
lake exe cache get                  # prebuilt Mathlib, once
lake build                          # check every proof
lake env lean .github/axioms.lean   # list the axioms of each main theorem
```

Papers build with `pdflatex paper.tex`. Scripts are single files: `cc -O2 -o search search.c` or `python3 search.py`.

CI rebuilds only the Lean files that changed and the files that import them, and skips Lean entirely when a pull request touches no Lean file. Once a week it checks everything from scratch.

## License

[Apache-2.0](LICENSE), the license of Mathlib and of formal-conjectures, whose statements some files copy verbatim.
