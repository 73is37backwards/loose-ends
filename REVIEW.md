# Result review and release gate

A result is not accepted merely because its paper looks plausible or Lean compiles. Every new or materially changed mathematical claim must pass these gates in order. Speed, problem age, and apparent importance never waive a gate. Work that fails a gate stays private, or is explicitly narrowed and reviewed again. Do not silently downgrade an incomplete proof into a purported solution.

## 0. Select a worthwhile candidate

For new research, apply the [candidate filter and priority-source checklist](PRIORITY.md) before substantial proof work. Proceed only for an elegant elementary insight or a substantial advance comparable with the strongest existing results. This filter does not restrict corrective audits of existing entries.

## 1. Identify the exact question and priority

- Obtain the original formulation, with authors, date/version, page and theorem/question number; compare it to current problem lists and formal statements. Record differences rather than silently choosing a convenient variant.
- Write the source statement and proposed result side by side. Check every quantifier, domain, hypothesis, convention, bound, constant, exceptional case and definition (including whether objects are finite, nonempty, labelled, ordered or induced). Prove an equivalence or implication if the formulations differ.
- Determine whether the result is a full proof, full refutation, strict subcase, improved bound, conditional result or computation. Check that the conclusion actually settles the stated scope.
- Search for the exact result, synonyms, equivalent reformulations, stronger theorems, earlier special cases, recent preprints, corrections, discussion and formal proofs. Search each applicable source in [PRIORITY.md](PRIORITY.md), including direct searches of high-volume solution repositories, current public problem registries and open as well as merged upstream pull requests, forks, and named theorem declarations (an open tag on the default branch may be stale). Read the closest primary sources, not just abstracts or search snippets. Screen priority early, then repeat against the final result just before release. Stop a novelty claim if earlier work implies the result. Record the closest antecedents and what is genuinely different; absence of a match is not proof of priority.
- Verify every citation against its actual edition: spelling and authorship, title, year, page, theorem numbering, DOI/arXiv version, URL, and the precise assertion cited. Check all applicability conditions, not just the citation's existence.

## 2. Challenge the mathematics

- Reconstruct the entire argument from its definitions on paper, without relying on a program's output or the author's assurances. Track a complete dependency chain from hypotheses to conclusion; every nontrivial step must have a proof or a precisely applicable reference. Check for circular reasoning, hidden assumptions, tautological reformulations and use of the desired conclusion as a premise.
- Check every formula, index range, inequality direction, floor/ceiling, sign, constant, divisibility claim, estimate, normalization and manipulation. Check quantifier order, uniformity of constants, limiting arguments, all existence/choice steps and what happens when an extremum is not attained.
- Test degenerate and boundary cases, small exact instances, equality cases, alternative conventions, counterexamples to weakened hypotheses and extreme parameter ratios. For constructions verify all constraints at once; for refutations verify the witness satisfies every hypothesis and violates the actual conclusion.
- Check that each invoked theorem's hypotheses are established in the current argument. Mark any genuinely external premise explicitly and distinguish conditional formal verification from a self-contained proof.
- Use an independent reviewer who did not develop the argument to try to falsify the result. The reviewer must read the source question, full proof and dependencies, not merely a summary. For substantive claims, separately review the mathematical argument and the statement-to-formalization correspondence. Recheck corrections; unresolved objections block release.

## 3. Verify the formal and computational evidence

- Make a crosswalk from each headline mathematical assertion to the exact Lean declaration(s), including source-equivalent definitions and any external hypotheses. Read the actual theorem types with implicit parameters; compare quantifiers, types, domains, hypotheses, conclusion and boundary cases to the paper. Ensure the main theorem proves the desired statement, not an easier abstraction, an inconsistent hypothesis or only a local lemma. Show equivalences/bridges in Lean when possible.
- Formalize every new inferential step for a claimed fully verified result. An accepted proof of an ingredient is not acceptance of the full theorem. If a published theorem is an explicit Lean premise, identify that exact theorem, verify its applicability in the paper and label the formal coverage honestly.
- Use the repository pin and clean/reproducible imports; compile all affected modules and the actual main declaration. Audit all headline declarations in `.github/axioms.lean`. Only the allowed standard axioms may appear; no proof holes, unsafe/native shortcuts, custom axioms, unverified solver assumptions or hidden external implementations. Do not infer proof coverage from a successful build alone.
- Run each relevant independent verifier using its documented inputs. Cross-check representative examples and, when practical, an independent implementation and deliberately invalid inputs/mutations. Ensure exhaustive searches really cover the whole declared domain; verify certificates rather than trusting solver claims. Record exact limits and results, including timeouts and unrun checks. Numerical evidence does not establish a universal assertion without a valid reduction.
- A different reviewer checks that computational and formal claims are supported by the actual artifacts. If any verification is unavailable or incomplete, record it; do not describe it as passed.

## 4. Review the manuscript and repository

- The manuscript is the paper of a signed result, which also follows [PAPERS.md](PAPERS.md), or the private written proof for an unsigned result. The public unsigned result stays compact: Lean, its README, and indispensable reproduction artifacts. Read the final manuscript line by line as a skeptical reader unfamiliar with the investigation. Introduce notation and objects before use, make important transitions explicit, explain the strategy and give a small correct example where it helps. Avoid unnecessary jargon, repeated text or logical jumps. Have the independent reviewer reconstruct the proof from the final manuscript, not from scratch notes.
- Compare all statements and proof scope across the abstract, introduction, theorem boxes, conclusion, paper title, problem README, results index, links and formalization. Match every hypothesis, constant and classification. Keep novelty and significance proportionate to the actual advance; do not conflate an open problem with an already resolved variant.
- Review grammar, terminology, consistent English spelling, symbols and formatting. Inspect changed Markdown in its GitHub rendering where possible; avoid unsupported math macros such as `\operatorname` (use a supported notation or plain prose). Confirm internal references and external source links. Verify the bibliography's actual citations and attribution; credits must describe documented roles, never infer human authorship from assistance.
- If there is a paper, regenerate the PDF from the exact final TeX source, build until references stabilize, examine build warnings, inspect every rendered page (including equations, tables, figures, page breaks and bibliography); ensure the committed PDF is the inspected output. Check all relative links, filenames, metadata and reproducibility instructions.
- Inspect the final diff for unrelated edits, incomplete files, stale outputs, scratch notes and duplicate material. Keep the public README concise. Do not publish private drafts, agent logs, or personal data.

## 5. Record evidence and release

Before opening a release PR, make a short evidence record for each new result in the PR body (not a session log). Include:
- Original question and exact result scope; candidate-filter justification, dated priority searches and closest primary sources, including scope comparisons and priority caveats.
- Mathematical review findings and resolution, with reviewer distinct from the proof developer.
- Headline Lean declaration(s), explicit premises, actual build/axiom results; any part not formalized.
- Computational checks and actual outcomes, including negative tests where appropriate.
- Manuscript/TeX/PDF consistency, citation and link checks; any remaining limitations.

Each gate must be marked pass, not applicable (with reason) or blocked (with reason) with concrete evidence, never assumed complete. A blocked applicable gate prevents release as an accepted result. A correction invalidating a prior check requires rerunning that check and its dependent checks.

Open the PR only after the above review. Inspect the exact change set and verify the CI run for its current head, including the Lean axiom audit; rerun checks after changes, and merge only with authorized scope and successful checks. Confirm the final main branch contains the intended files. For post-release errors, correct the affected claims/artifacts and re-review the impacted dependencies; do not merely edit their description to conceal the issue.
