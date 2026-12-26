# Priority and candidate selection

Use this checklist before committing substantial time to a problem, and repeat it for the final theorem immediately before opening a PR. It complements [REVIEW.md](REVIEW.md); it is not evidence that a particular result is novel.

## Candidate filter

A new result must meet at least one of these two standards:

- Elegant elementary idea. The difficult part is finding the decisive insight, not following the resulting proof. Prefer a short chain of transparent algebraic identities, inequalities or transformations that a motivated secondary-school student can reconstruct and defend after learning the necessary definitions. A routine calculation, mechanical finite check or trivial special case is not enough.
- Substantial research advance. The result would rank among the strongest in [RESULTS.md](RESULTS.md) by scope, depth, difficulty, and significance in the original literature. Compare it with the closest existing theorem and explain exactly what changes. Age, length, the number of cases checked and the use of advanced tools are not substitutes for importance.

If neither applies, change candidate. If the literature already settles the stated question, stop the novelty investigation; consider an extension only if it independently meets one of these standards. An elegant independent proof may be useful for exposition, but must be labelled as such, with the earlier result and its date.

## Search sources

Search by the original authors and question number, arXiv identifier (with and without version suffix), DOI, mathematical statement and equivalent reformulations. Include spelling variations, aliases, and distinctive formula fragments. For GitHub, search issues, open and closed PRs, repository text, default branch and relevant active branches; do not rely on a README or a single web-search result. Run unscoped global searches as well as direct searches within the named stores; new independent repositories may not be indexed by ordinary web search. Follow links to the actual statement and proof, and compare their scopes and dates. If a local checkout or index is used, record the fetched revision and refresh it before publication.

### Primary literature and official problem records

- Original paper, journal, author website and updated arXiv versions; search [arXiv](https://arxiv.org/), [zbMATH Open](https://zbmath.org/), [Crossref](https://search.crossref.org/), [OpenAlex](https://openalex.org/), [DataCite Commons](https://commons.datacite.org/), [Google Scholar](https://scholar.google.com/) and relevant references/citing papers.
- [Erdős Problems](https://www.erdosproblems.com/), including the exact problem's forum; [OEIS](https://oeis.org/) including references and internal history; [MathOverflow](https://mathoverflow.net/); authoritative subject-specific lists and author announcements.
- [Hexagon](https://hexagonmath.org/), [Zenodo](https://zenodo.org/) and [Preprints.org](https://www.preprints.org/): check current manuscripts, version history and associated code.

### High-volume solution stores (check directly, even when the general search is empty)

| Source | Where to check |
| :--- | :--- |
| [TrureTuring](https://github.com/the-omega-institute/trureturing) | Search PRs/issues, Problems, Blueprint, Lean files and Library; also its [problem dossiers](https://the-omega-institute.github.io/trureturing-mdbook/open-problems.html) and [public catalogue](https://www.trureturing.org/conjectures). |
| [Left to Solve](https://lefttosolve.com/solved) | Results and exact problem entries, plus [open-math-agents](https://github.com/lefttosolve2/open-math-agents) PRs, merged proofs and pending statement audits. |
| [Google DeepMind Formal Conjectures](https://github.com/google-deepmind/formal-conjectures) | Exact Lean statement, `formal_proof` metadata, open/merged PRs, forks and linked Palomar records. |
| [OpenAI mathematics](https://github.com/openai/math) | Overview, preprints, source, proof artifacts, linked updates and corrections. |
| [LuminaBench](https://github.com/LuminaBench/solved-conjectures) | Proof/counterexample ledger, solves, linked papers and announcements; not only the showcase. |
| [Cinna Davis](https://github.com/1337isnot1337/solved-conjectures) | Full and partial results, verification notes and [dated research history](https://itsdavis.com/solved-conjectures/history/). |
| [DannyExperiments](https://github.com/DannyExperiments/Resolved-Open-Problems) | Index, individual repositories, papers, DOIs, audit records. |
| [Open Math Results](https://github.com/kolinhuang0427/open-math-results) | Exact question identifiers and proof files. |
| [Rethlas results](https://github.com/frenzymath/Rethlas_results) | Manuscript index and associated research papers. |
| [AIM](https://github.com/MColbrook/AIM) | Resolution archive and reviews, especially analysis/operator theory. |
| [Kiwi Math](https://github.com/aadrianvv/kiwi-math-slopdrop) | Full problem tree, proof files, companion results, dated review reports and earliest commits. |
| [Truth Mines](https://github.com/tomato414941/truth-mines) | Open and closed PRs, formal statements and first proof commits. |
| [mxym/math](https://github.com/mxym/math) | Research directories, PRs and exact theorem statements. |
| [MathNotSlop](https://github.com/alexlegeartis/MathNotSlop) | Results tree, source proof files and earliest commits; check related partial and complete statements. |
| [ProveIt](https://github.com/VladimirReshetnikov/ProveIt) | Article sections, Lean proofs and historical revisions; search the text of large papers, not just problem folders. |
| [ai4math-results](https://github.com/Horace-Maxwell/ai4math-results) | Papers, formal proofs, release tags and their Zenodo records. |
| [oeis-conjectures-lean](https://github.com/wray-lee/oeis-conjectures-lean), [justsomepaper](https://github.com/vexpaer/justsomepaper) | Exact theorem declarations, computation certificates, early commits and CI; especially for number theory, OEIS and permutation problems. |
| [OpenRSI physics-commons](https://github.com/OpenRSI-Foundation/physics-commons), [unsolved-science](https://github.com/Okidoki9903/unsolved-science) | Issues and PRs, linked proof repositories and precise scope. |

### Registries and cross-project claim indexes

- [Palomar Registry](https://palomar-registry.org/), [ProofXiv](https://proofxiv.org/), [aiXiv](https://aixiv.online/), [Is It Solved?](https://isitsolved.com/), [Conjectures.io](https://conjectures.io/), [Clopen Solutions](https://clopen.solutions/) and [UnsolvedMath](https://www.unsolvedmath.com/).
- [Open Proof Network](https://openproofnetwork.org/problems/?filter=all), [Trough](https://trough.jackmccarthy.org/) and [House of Vibe Research](https://research.houseofvibe.ai/problems/): inspect the exact problem, dated proof/claim records, and links to the original artifacts. Distinguish a project-specific partial result from a solution.
- [Evidence Press](https://evidencepress.org/releases/), [Mathematics Distributed Systems](https://mathematics.distributed.systems/) and [Orchard Math](https://math.orchardai.ai/): check their dated claim archives and linked artifacts, distinguishing candidate claims from verified results.
- [AI Proof Watch](https://aiproofwatch.com/), [Math Release Atlas](https://jkbennitt.github.io/math-release-atlas/), [VibeMath](https://github.com/cyanseek/VibeMath), [Vibemathed](https://github.com/mrconter1/vibemathed) and [awesome-ai-math](https://github.com/alvarlaigna/awesome-ai-math). These aggregate many other sources, including lab releases not indexed under the author's problem number. Follow their upstream links rather than attributing a proof to an aggregator.
- [World Research State](https://worldresearchstate.com/research/index.json) and its [answers index](https://worldresearchstate.com/research/answers/index.json): search both full catalogs by source ID and mathematical aliases, then open the dated version of the underlying proof PDF.
- [EulerSolve](https://eulersolve.org/papers/), [AIRR](https://airr.science/agent-index.ndjson) and [Luminary Oddities](https://research.luminaryoddities.org/): check their paper and agent catalogs, linked DOIs and full dated versions. Titles and claimed solutions alone are not verification.
- Add new relevant repositories as they appear. For specialised questions, include the appropriate benchmark, collaborative project or subject-specific list.

No directory or index is authoritative for novelty. Distinguish a source that poses the question, a proof claim, a checked Lean statement, a partial result, an independent reconstruction and a publication. An earlier unreviewed claim is a lead to inspect, not proof by itself. Compare dates of the earliest available matching proof, not just later merge dates or the date a search engine indexed it. If two proofs are independent, report chronological priority separately from mathematical correctness; cite the earlier proof and describe what is new, if anything, in the later one.

## Evidence required

In the problem's `verification.md` or PR body, record the search date, original source/version, exact query aliases, source groups checked, relevant matches or lack of matches, inaccessible sources, and the closest prior result with its exact scope and date. Repeat for the final result, including all new corollaries and extensions. An unresolved serious overlap or missing applicable source check blocks a novelty claim. A query returning no result is not a guarantee of priority.
