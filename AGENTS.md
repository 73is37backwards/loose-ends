# Repository instructions

`loose-ends` publishes proofs, counterexamples and partial results. Accuracy, attribution and reproducibility take precedence over speed. Use English for repository prose.

## Where things go

| Path | Purpose |
| :--- | :--- |
| [README.md](README.md) | Project landing page; link to the index rather than duplicating it. |
| [CONTRIBUTING.md](CONTRIBUTING.md) | Practical contribution guide for humans and agents. |
| [templates/problem-readme.md](templates/problem-readme.md) | Required problem-page structure. |
| [RESULTS.md](RESULTS.md) | Results that are new here: two per row, each with its name and an icon for proved, refuted or partial. |
| [site/results.txt](site/results.txt) | Complete index of the problem folders (a row per result group, including links to companion developments), read by the website. |
| [site/](site/) | The website: [how it is built and tested](site/README.md) and [its visual contract](site/DESIGN.md). |
| `problems/<slug>/` | One problem or clearly scoped result. Use `erdos_NNNN` or a descriptive `snake_case` slug. |
| `paper.tex`, `paper.pdf` | Paper of a signed result; see [PAPERS.md](PAPERS.md). |
| `lean/`, `scripts/`, `data/`, `notes/` | Formal proofs and indispensable reproduction scripts or certificates. Keep unsigned results compact: README and Lean, plus necessary verification inputs. |
| [palomar/](palomar/) | Registry submissions; follow the [Palomar instructions](palomar/README.md). |

Keep this file static: no triage, dates, session logs, or problem-specific findings. Put durable research detail in the problem's notes; keep unfinished investigations off the public main branch unless the maintainer explicitly requests otherwise.

## Problem pages

Use [the problem README template](templates/problem-readme.md): a title, a compact source/status preamble and exactly the three sections below, in order. Separate metadata lines with Markdown hard breaks. Begin Status with `Proved`, `Refuted`, `Partial` or `Already known`, matching the index classification; qualify the exact scope briefly. When the main result had been proved before, use “Already known” and keep the problem out of `RESULTS.md`; the website keeps it.

1. Statement and result: the question, what the result settles, important hypotheses and what remains open.
2. Prior work: the closest published or independent work and the difference from the result here. Link primary sources.
3. Verification and files: label exactly what Lean, an analytic proof, or a program checks. Link to artefacts rather than copying signatures, full proof sketches, command transcripts or inventories.

Prefer about 150–250 words, not a hard limit. Avoid repeating the result or references between sections, but never omit a hypothesis, exception, precise source, prior credit, formal premise or verification limitation merely to shorten a page. For unsigned results, link existing archived evidence or the PR rather than adding long notes. Do not remove citations, historical attribution, or disclosures required by a publication venue. The structure is checked by `python3 .github/check_readmes.py`.

## Authorship and papers

The general note is in [README.md](README.md#authorship); do not repeat it on each page. Add an `Author: <name>` line after `Status` only when the maintainer says that this person helped solve the result and has checked it. Otherwise leave the line out.

Only signed, personally reviewed results have a paper. For unsigned results, keep a concise README and Lean, plus only the scripts or certificates needed to reproduce a check. Keep extended drafts and review evidence private or in the PR record; label any claims not formalized. Follow [PAPERS.md](PAPERS.md), and never push or upload a paper before its author has read it and said yes.

## Verification and release

Every new or changed mathematical result must pass the mandatory [result review and release gate](REVIEW.md) before being accepted or published. A green build alone is insufficient; an unresolved review objection or missing applicable check blocks release.

- For new research, apply the [candidate and priority checklist](PRIORITY.md) before starting and before release. Check the original source, relevant primary literature, high-volume repositories, known formalizations and, where applicable, the problem's public discussion. Cite earlier and independent work. A search that finds nothing is not a priority guarantee.
- Separate a complete solution, a conditional theorem, a specific case and numerical evidence. State external assumptions explicitly. Do not label a result “Lean” if Lean checks only an ingredient.
- Put each new headline theorem in [.github/axioms.lean](.github/axioms.lean). Use only the standard axioms `propext`, `Classical.choice` and `Quot.sound`, and the repository's pinned toolchain and Mathlib. Do not add `sorry`, `admit`, custom axioms, `native_decide`, `implemented_by` or `@[extern]` in proofs; `sorry` is reserved for Palomar challenge statements. Use kernel-checked computation and pass external results as explicit hypotheses if not formalized.
- Preserve the module conventions (`module`, `public import`, `@[expose] public section` and one namespace per problem). Link verbatim imported problem statements or prove equivalence to the chosen formulation. Keep any increases in elaborator limits local.
- Provide script inputs and expected output; where practical, test a deliberately wrong variant. Do not commit scratch files, compiler by-products, secrets, or agent-session links.

```sh
lake exe cache get
lake build
lake build problems.<slug>.lean.main
lake env lean .github/axioms.lean
```

Run Lean commands from the repository root. Read the actual toolchain pin in [lean-toolchain](lean-toolchain). [The CI workflow](.github/workflows/ci.yml) checks only what a change touches: [.github/changes.py](.github/changes.py) decides between the Lean build, the [website](site/README.md) and the reproduction manifests, and `build`, the required check, passes when all that was needed did. A new kind of file that some check reads goes there, with a case in its test. If the cache or a check is unavailable, state what did not run.

## Website

Read [the visual contract](site/DESIGN.md) before changing how anything looks or moves; it overrides personal taste.

- Correct the shared rule, not one page: styles in `site/src/site.css`, formulas in `site/tex.py`, objects and their shadows in `site/assets/solid.js`, the proof viewer in `site/assets/layers.js`, `tree.js` and `climb.js`. Never edit a generated file.
- A decision about style goes into the contract as a rule with a name, and gets a test with the comment `rule: name`. If a change on purpose breaks a rule, change the rule and its test in the same commit.
- Write formulas in plain TeX, with a slash or `\frac`; the builder chooses the form for the page. If it asks what a slash divides, write `\frac`.
- Look at every changed page in both themes, on a wide and a narrow window, and in Safari as well as Chrome, before accepting new expected output (`drawn`, `small`, photographs). Never accept output only to make a test pass.
- After changing `solid.js` or `objects.js`, run `python3 site/add.py`: every picture has to match its code.
- Run `python3 site/test.py quick` while working and `python3 site/test.py` before proposing merge. Do not edit files of the site while its tests run.

## Git

Work on a descriptive branch rather than pushing directly to `main`. Keep documentation changes separate from mathematical changes. Before proposing merge, inspect the diff, check affected links and reproduce the relevant verification. Do not merge without the maintainer's authorization.
