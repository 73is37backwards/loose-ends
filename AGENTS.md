# Repository instructions

`loose-ends` publishes proofs, counterexamples and partial results. Accuracy, attribution and reproducibility take precedence over speed. Use English for repository prose.

## Where things go

| Path | Purpose |
| :--- | :--- |
| [README.md](README.md) | Project landing page; link to the index rather than duplicating it. |
| [RESULTS.md](RESULTS.md) | Complete index, grouped into proofs, refutations and partial results. |
| `problems/<slug>/` | One problem or clearly scoped result. Use `erdos_NNNN` or a descriptive `snake_case` slug. |
| `paper.tex`, `paper.pdf` | Manuscript source and rendered PDF, kept together. |
| `lean/`, `scripts/`, `data/`, `notes/` | Formal proofs, reproducible checks, data and detailed notes. Create only the directories needed. |
| [palomar/](palomar/) | Registry submissions; follow the [Palomar instructions](palomar/README.md). |

Keep this file static: no triage, dates, session logs, or problem-specific findings. Put durable research detail in the problem's notes or paper; keep unfinished investigations off the public main branch unless the maintainer explicitly requests otherwise.

## Problem pages

Use a title, a `Source` line and a `Status` line, followed by:

1. **Statement and result**: the question, what the result settles, important hypotheses and what remains open.
2. **Prior work**: the closest published or independent work and the difference from the result here. Link primary sources.
3. **Verification and files**: label exactly what Lean, an analytic proof, or a program checks. Link to artefacts rather than copying signatures, full proof sketches, command transcripts or inventories.

Prefer a single screen of text; move longer material to linked detail pages grouped by topic. Do not remove citations, historical attribution, or disclosures required by a publication venue.

## Authorship and AI disclosure

Authorship is recorded on each problem page, in an `Author` line after `Status`. Credit people only for documented roles. The maintainer decides which case applies; when in doubt, use the last one and ask.

| Case | Manuscript | Problem page |
| :--- | :--- | :--- |
| A person contributed and can defend the result | Their name and an AI disclosure | `Author: <name> (AI-assisted)` |
| A person contributed but cannot yet defend it | No author, or their name marked as a draft under review, with an AI disclosure | `Author: <name> (draft under author review)` |
| The result was obtained entirely with AI | `\author{}` | `Author: none (AI-generated). Maintainer: Álex Lidón Murcia` |

The disclosure is a `\section*{AI disclosure}` adjusted to what actually happened, for example: “AI tools assisted with exploration, proof development, Lean formalization and checks. The author takes responsibility for the content.” A draft under review states that the verification is not finished instead of claiming responsibility for it.

## Verification and release

Every new or changed mathematical result must pass the mandatory [result review and release gate](REVIEW.md) before being accepted or published. A green build alone is insufficient; an unresolved review objection or missing applicable check blocks release.

- For new research, apply the [candidate and priority checklist](PRIORITY.md) before starting and before release. Check the original source, relevant primary literature, high-volume repositories, known formalizations and, where applicable, the problem's public discussion. Cite earlier and independent work. A search that finds nothing is not a priority guarantee.
- Separate a complete solution, a conditional theorem, a specific case and numerical evidence. State external assumptions explicitly. Do not label a result “Lean” if Lean checks only an ingredient.
- Put each new headline theorem in [.github/axioms.lean](.github/axioms.lean). Use only the standard axioms `propext`, `Classical.choice` and `Quot.sound`, and the repository's pinned toolchain and Mathlib. Do not add `sorry`, `admit`, custom axioms, `native_decide`, `implemented_by` or `@[extern]` in proofs; `sorry` is reserved for Palomar challenge statements. Use kernel-checked computation and pass external results as explicit hypotheses if not formalized.
- Preserve the module conventions (`module`, `public import`, `@[expose] public section` and one namespace per problem). Link verbatim imported problem statements or prove equivalence to the chosen formulation. Keep any increases in elaborator limits local.
- Provide script inputs and expected output; where practical, test a deliberately wrong variant. Build papers twice and check references. Do not commit scratch files, compiler by-products, secrets, or agent-session links.

```sh
lake exe cache get
lake build
lake build problems.<slug>.lean.main
lake env lean .github/axioms.lean
```

Run Lean commands from the repository root. Read the actual toolchain pin in [lean-toolchain](lean-toolchain). [The CI workflow](.github/workflows/ci.yml) checks only what a change touches: [.github/changes.py](.github/changes.py) decides between the Lean build, the [website](site/README.md) and the reproduction manifest, and `build`, the required check, passes when all that was needed did. A new kind of file that some check reads goes there, with a case in its test. If the cache or a check is unavailable, state what did not run. Use `pdflatex paper.tex` from the manuscript directory unless it documents a different build.

## Git

Work on a descriptive branch rather than pushing directly to `main`. Keep documentation changes separate from mathematical changes. Before proposing merge, inspect the diff, check affected links and reproduce the relevant verification. Do not merge without the maintainer's authorization.
