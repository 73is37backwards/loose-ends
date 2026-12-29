# Contributing to loose-ends

Corrections, overlooked references, counterexamples and substantial mathematical advances are welcome. Accuracy and attribution matter more than the number of results.

## Before contributing

- [Open an issue](https://github.com/73is37backwards/loose-ends/issues/new/choose) to suggest a problem, share a result, flag a possible error or earlier work, or ask a question. A short description is enough; a proof, counterexample or primary citation is helpful if available.
- For a new result, check the literal source question and the [research and priority guide](PRIORITY.md) first. Do not claim novelty merely because a search returned nothing.
- Follow [AGENTS.md](AGENTS.md) for repository conventions and [REVIEW.md](REVIEW.md) for the mathematical release gate.

## Submit a pull request

1. Use a descriptive branch. Keep a single coherent mathematical result or correction per PR; separate unrelated changes.
2. Follow the [problem README template](templates/problem-readme.md). Use English, state the precise scope and link the Lean development. Keep unsigned results compact: README, Lean and indispensable reproduction inputs only. For a new entry, update the appropriate index and follow [the website instructions](site/README.md#a-new-problem).
3. Use the pinned Lean and Mathlib versions. State every external mathematical premise explicitly; audit the headline theorems with only the allowed standard axioms. Do not use proof holes or shortcuts excluded by [AGENTS.md](AGENTS.md).
4. Include independent checks where appropriate and instructions to reproduce them. Record the exact statement, sources, prior overlap, proof review, formal coverage, test outcomes and remaining limitations in the PR body.
5. For a signed paper, follow [PAPERS.md](PAPERS.md); do not assign authorship or publish unapproved drafts. Describe AI assistance and human contributions honestly.

## Local checks

Run from the repository root:

```sh
lake exe cache get
lake build
lake env lean .github/axioms.lean > /tmp/loose-ends-axioms.txt
python3 .github/check_axioms.py .github/axioms.lean /tmp/loose-ends-axioms.txt
python3 .github/check_readmes.py
python3 .github/check_manifests.py
python3 site/test.py quick
```

`site/test.py quick` is enough for a problem page. A change to the website itself needs `python3 site/test.py`, and follows [its visual contract](site/DESIGN.md).

A passing CI run does not replace mathematical review. Acknowledge failed or unrun checks and do not request merge while an applicable gate is unresolved.
