# Papers

Only results that carry their author's name get a paper. For results not yet personally reviewed and signed, keep only a concise README, Lean code and any indispensable reproducibility inputs. Do not add a separate manuscript, lengthy proof notes or redundant logs. Distinguish any written-only arguments from Lean verification; record detailed review evidence in the PR or privately.

**Nothing goes out before the author reads it.** Send the PDF to Álex and wait for an explicit yes before pushing it, opening a pull request with it or uploading it anywhere. Every later change needs a new yes.

## Format

Start from [templates/paper.tex](templates/paper.tex) and keep its preamble. The parts have these titles, in this order:

1. Abstract: the question, the answer and the main idea.
2. Introduction: the question, the main theorem, the idea of the proof and what stays open. It ends with Prior work: what was known, independent proofs and what is new.
3. The sections of the proof, each with a title that says what it does.
4. Formal verification: what Lean checks and what it does not.
5. AI disclosure: one to three sentences on which tool was used and how it helped with this paper.
6. References, with a DOI or arXiv link where there is one.

## Writing

Write as one mathematician explaining the proof to another. Say what a step is for, then do it. Use short sentences and common words, define each object before using it, and give a small example when a definition is hard to picture. Leave out praise, repetition and the history of the research. Never cover a gap with “clearly”.

A change of wording keeps every hypothesis, constant and conclusion. Compare the statements with the previous version, the problem page and Lean; then run `tectonic paper.tex` and look at every page.
