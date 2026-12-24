# Verification

Review date: 24 December 2026.

## Gate 0 — candidate (pass)

The question is the extremal problem behind a 2005 conjecture on reduced bodies, the maximum-area counterpart of Pál's 1921 theorem. The answer is exact, applies to all planar reduced bodies and is not a special case.

## Gate 1 — source, scope and priority (pass, bounded search)

- Source: [Kominers, arXiv:2606.28612v1](https://arxiv.org/abs/2606.28612), 26 June 2026, Section 7: for the supremum $M$ of the areas of planar reduced bodies of thickness $1$, "The exact value of $M$, whether it is attained, and if so by what body, are open questions." The paper answers the first two questions; since $M$ is not attained, the third one is void. The definition of a reduced body is the same.
- Closest earlier results: Lassak (2005), the bound $\pi/4$ for reduced polygons; Kominers (2026), a reduced body of area $0.786215\ldots$. [Pan and Jin (2026)](https://arxiv.org/abs/2612.11865) prove that strictly convex reduced bodies of any dimension have constant width; they give no area bound, and in the plane this is the case without gaps, where the area is at most $\pi/4$. (Most of that paper was read; the last third only in summary.)
- Searches on 24 December 2026, at the choice of the problem and again for the final value: `2606.28612`, `Lassak`, `Kominers`, `reduced body/bodies`, `thickness`, `maximal/largest area`, `(π+√3)/6`. General web search, arXiv, OpenAlex and Zenodo; GitHub issues, pull requests and code in TrureTuring, Left to Solve, Formal Conjectures, OpenAI/math, LuminaBench, Cinna Davis, DannyExperiments, Open Math Results, Rethlas, AIM, VibeMath, Vibemathed, sniper and aftd; start or index pages of Palomar, ProofXiv, Hexagon, aiXiv, Is It Solved?, Clopen, Left to Solve, TrureTuring, Open Proof Network, Trough, House of Vibe, Evidence Press, Mathematics Distributed Systems, Orchard Math, AI Proof Watch and Math Release Atlas. No solution was found.
- Limits: Conjectures.io (HTTP 522) and UnsolvedMath (HTTP 429) were not available. Several registry pages load their entries dynamically, so a page without a match is weak evidence. MathOverflow, zbMATH, Google Scholar and Preprints.org were only covered through the general web search. This is not a guarantee of priority.

## Gate 2 — mathematics (pass)

An independent reviewer (an AI agent which did not develop the proof) reconstructed Sections 2–5, the supersolution lemma, the discretization argument, the near-region lemma and the case logic, and compared the programs with the text line by line. No mathematical error was found. The review found:

- four of the parameter rows for the far region gave bounds above the target, because of a bad multiplier $k$; they were replaced (and one tight row was improved) and rerun;
- missing explanations in Sections 6.2 and 6.3 (one window for each landing point, derivative bounds, the state before the second gap), now added;
- no overlap between the near and the far regions; the near box was enlarged to $s\le8.1^\circ$, $g_2\ge51.9^\circ$ and proved again;
- minor points of notation, and an exit code which did not signal failure. All were corrected.

The same reviewer then checked the corrected text, the final results and the table, and repeated the tightest case with $N=8000$ (the same bound, $0.103566$). There was no remaining mathematical objection; the last remarks were on wording and were applied.

The reviewer also tried to beat the bound by optimizing two to seven gaps, their signs and the density. The best value was $J=0.107359$, near the expected optimum, against $\varphi^*=0.107503$.

## Gate 3 — formal and computational evidence

**Lean: main theorem not formalized.** The result is labelled as a paper with a computer-assisted upper bound. [lemmas.lean](lean/lemmas.lean) contains only elementary ingredients: `gap_inequality` (Lemma 8), `phi_le` (short gaps, Section 6.1), `phi_add` and `sum_phi_le` (used in Lemma 9), and `limit_area` (the two forms of the constant). They compile with warnings as errors under the repository's pins and use only `propext`, `Classical.choice` and `Quot.sound`.

Commands, from `scripts/`:

```sh
cc -O3 -march=native -ffp-contract=off -o /tmp/far_bound far_bound.c -lm
python3 run_far.py /tmp/far_bound 4     # about 40 minutes on 4 cores; writes far_results.txt
python3 run_far.py --check              # only checks the recorded results and the coverage
c++ -std=c++17 -O2 -ffp-contract=off -o /tmp/local_bound local_bound.cpp && /tmp/local_bound
python3 check_construction.py
DUMP=/tmp/v.bin /tmp/far_bound 2000 .08 49.5 50 .4 0 0; python3 check_supersolution.py /tmp/v.bin
python3 check_supersolution.py /tmp/v.bin bad   # negative control
```

| Check | Outcome |
| :--- | :--- |
| Far region, 71 + 27 cases | all bounds below $0.1036$ (target $0.107503$); coverage check `PASS`; a raised bound or a deleted interval gives `FAIL` |
| Near region (interval arithmetic) | `cube: 1 1`, `outside cube: PROVED`, 11,575 boxes, no failures |
| Construction, area and width from boundary points | areas $0.80052$ to $0.81225$, width $1$; the control $g=61^\circ$ violates $\lvert\rho\rvert\le1$ |
| Random test of the computed function (about 24 million points) | no violation; a lowered function is rejected |

The run of `far_bound` with $N=2000$ in the last test prints `FAIL`: this mesh is too coarse for the bound, but the inequalities which are tested hold for every mesh.

Limits: `check_supersolution.py` tests only the function $V_2$ (case (a) and the last state of case (b)), not $V_0$ and $V_1$; the reviewer tested their transitions once, on a coarse mesh, without finding a violation. `far_bound.c` uses double precision with an allowance of $10^{-12}$ per step, not interval arithmetic. `local_bound.cpp` assumes that the C library's trigonometric functions have an error below 1.8 units in the last place. The programs were run on one machine (Apple silicon, clang).

## Gate 4 — presentation (pass)

The paper was compiled with Tectonic (which repeats the run until the references are stable) without warnings about references or overfull boxes. All pages were inspected as rendered. Author, year, volume and pages of the references by Lassak and by Lassak and Martini were compared with Crossref; the quotation and the definition were compared with the text of the arXiv paper.

## Gate 5 — release

The CI of the pull request must pass on its final head. Merging is the maintainer's decision.
